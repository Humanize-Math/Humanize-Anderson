"""Independent quadratures for the finite correction in the 4D elliptic model.

Run with Python 3 and NumPy. No files are read or written.

Use the smooth unit-mass radial density proportional to
exp(-1/(1-|x|^2)) on the unit ball. We evaluate the heat-regularized
Fourier integral and the physical-space logarithmic potential separately.
We also test an ellipsoidal deformation and the sign of the correction.
These are numerical checks of finite constants. They make no assumption
about the Green kernel and do not test convergence in law.
"""
from math import log, pi
import numpy as np


def gauss01(n):
    x, w = np.polynomial.legendre.leggauss(n)
    return (x + 1.0) / 2.0, w / 2.0


def sphere(n):
    # First coordinate of a uniform point on S^3. Use Chebyshev quadrature
    # of the second kind for the density 2*sqrt(1-t*t)/pi.
    t = np.arange(1, n + 1, dtype=float) * (pi / (n + 1))
    return np.cos(t), 2.0 / (n + 1) * np.sin(t) ** 2


def radii(n):
    r, w = gauss01(n)
    w *= r**3 * np.exp(-1.0 / (1.0 - r*r))
    return r, w / w.sum()


def expected_log_pair(r, w):
    # For radii s <= t, the spherical average of log|s*U + t*V| is
    # log(t) + (s/t)^2/4. In the log series in the angle, the sin^2
    # weight on S^3 keeps only the second cosine. The diagonal is included.
    order = np.argsort(r)
    r = r[order]
    w = w[order]
    mass = np.cumsum(w) - 0.5 * w
    second = np.cumsum(w * r**2) - 0.5 * w * r**2
    return 2.0 * np.sum(w * (mass * np.log(r) + second / (4.0 * r**2)))


def log_space(n):
    r, w = radii(n)
    pair = expected_log_pair(r, w)
    ct, cw = sphere(n)
    x = r[:, None, None]
    y = r[None, :, None]
    norm = np.sqrt((x-y)**2 + (2.0*x*y)*(1.0+ct[None, None, :]))
    weights = w[:, None, None] * w[None, :, None] * cw[None, None, :]
    # The sum of each pair still has a uniform direction given its radius.
    four = expected_log_pair(norm.ravel(), weights.ravel())
    return 0.125 + 0.5 * (np.euler_gamma - log(2.0) + pair + four)


def fourier_grid(nr=112, na=196, intervals=2200):
    # Integrate in log frequency, using a distinct grid for the transform.
    # The largest heat cutoff here is 4096.
    x = np.linspace(-29.0, log(202.0), intervals + 1)
    w = np.full(x.shape, x[1] - x[0])
    w[[0, -1]] *= 0.5
    k = np.exp(x)
    r, rw = radii(nr)
    t, tw = sphere(na)
    z = (r[:, None] * t[None, :]).ravel()
    weight = (rw[:, None] * tw[None, :]).ravel()
    f = np.empty_like(k)
    for i in range(0, k.size, 64):
        block = k[i:i+64]
        f[i:i+64] = np.einsum("ij,j->i", np.cos(block[:, None] * z), weight)
    return k, w * (f**4 + f**2)


def heat_space(k, wt, ell, scale=1.0):
    # On a ray with Fourier stretch 'scale', substitute r'=scale*r
    # before evaluating the heat multiplier. The Jacobian of dr/r is one.
    multiplier = -np.expm1(-(ell*k/scale)**2)
    return 5.0/8.0 + log(ell) - 0.5 * np.sum(wt * multiplier**2)


def verify():
    by_space = [log_space(n) for n in (40, 64, 96)]
    k, wt = fourier_grid()
    ells = (256.0, 1024.0, 4096.0)
    by_heat = [heat_space(k, wt, ell) for ell in ells]
    # The first neglected term in the heat formula is proportional to ell^-2.
    extrapolated = (16.0 * by_heat[-1] - by_heat[-2]) / 15.0
    print("Physical-space integral (40, 64, 96 nodes per variable)")
    print("  ", " ".join(f"{z:.12f}" for z in by_space))
    print("Heat integral (ell = 256, 1024, 4096)")
    print("  ", " ".join(f"{z:.12f}" for z in by_heat))
    print("Extrapolated heat value", f"{extrapolated:.12f}")
    print("Absolute difference   ", f"{abs(extrapolated-by_space[-1]):.3g}")
    assert abs(extrapolated-by_space[-1]) < 3.0e-8
    assert abs(by_space[-1]-by_space[-2]) < 9.0e-8
    assert abs(by_heat[2]-by_space[-1]) < 1.0e-7

    t, w = gauss01(112)
    A, B = 4.0, 0.25
    d = A*t + B*(1.0-t)
    stretches = np.sqrt(d)
    exact_shift = 0.5 * ((A*log(A) - B*log(B))/(A-B) - 1.0)
    angle_shift = 0.5 * np.dot(w, np.log(d))
    measured = []
    for ell, base in zip(ells, by_heat):
        ellipsoid = np.dot(w, [heat_space(k, wt, ell, c) for c in stretches])
        measured.append(ellipsoid - base)
    delta_heat = (16.0 * measured[-1] - measured[-2]) / 15.0
    pair = (np.dot(w, A*t/d) - 0.5) / (8.0*pi**2)
    other_pair = (np.dot(w, B*(1.0-t)/d) - 0.5) / (8.0*pi**2)
    check_pair = (A*((A-B)-B*log(A/B))/(A-B)**2 - 0.5)/(8.0*pi**2)
    print("Ellipsoid diag(2, 2, 1/2, 1/2)")
    print("  C_psi - C_phi, heat    ", f"{delta_heat:.12f}")
    print("  C_psi - C_phi, exact   ", f"{exact_shift:.12f}")
    print("  First two kinetic terms", f"{pair:.12f}")
    print("  Last two kinetic terms ", f"{other_pair:.12f}")
    assert abs(delta_heat-exact_shift) < 1.0e-9
    assert abs(angle_shift-exact_shift) < 1.0e-13
    assert abs(pair-check_pair) < 1.0e-14 and abs(pair+other_pair) < 1.0e-14
    assert pair > 0 and exact_shift > 0
    for a in (0.25, 2.0, 3.0):
        difference = [
            heat_space(k, wt, ell, a) - base for ell, base in zip(ells, by_heat)
        ]
        shift = (16.0 * difference[-1] - difference[-2]) / 15.0
        assert abs(shift-log(a)) < 1.0e-9
    print("All quadrature checks passed.")


if __name__ == "__main__":
    verify()
