"""Direct numerical check of the heat integrals in Section 9.

This file stands alone. It uses no table of multiplicities and does not
import the symbolic checker. All entries use I_* = 1 and Z = z times the
identity. The check covers the displayed finite integrals only. Neither
roundoff nor quadrature errors are certified bounds on any analytic
remainder in the proof.

Run with Python 3.9 or later. No third-party packages are needed.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import cos, exp, expm1, fsum, pi


def gauss_legendre(n):
    """Nodes and weights on the unit interval."""
    for j in range(1, n + 1):
        t = cos(pi * (j - 0.25) / (n + 0.5))
        for _ in range(20):
            a, b = 1.0, t
            for i in range(2, n + 1):
                a, b = b, ((2*i - 1)*t*b - (i - 1)*a)/i
            deriv = n * (a - t*b)/(1.0 - t*t)
            step = b/deriv
            t -= step
            if abs(step) < 3e-16:
                break
        yield (1.0 + t)/2, 1.0/((1.0 - t*t)*deriv*deriv)


def integrate(f):
    return fsum(weight*f(x) for x, weight in nodes)


def bracket(f):
    """Integral with density exp(-x) on [0,64], in panels of length two."""
    return fsum(2*integrate(lambda u: exp(-a-2*u)*f(a+2*u))
                for a in range(0, 64, 2))


def k(x):
    return -expm1(-x)/x if x else 1.0


def J(x):
    return integrate(lambda t: (k(x*t) - 1.0)/t)


@lru_cache(None)
def joined_pair(a, b, c, d):
    """Integrate over all three heat times, without partial fractions."""
    def value(u, w, v):
        det = ((1 + v*(a*a*u + c*c*w))*(1 + b*b*u + d*d*w)
               - v*(a*b*u + c*d*w)**2)
        return 1.0/(det*det)
    return integrate(lambda u: integrate(
        lambda w: integrate(lambda v: value(u, w, v))))


def plus(p, q):
    return p[0] + q[0], p[1] + q[1]


def label(p):
    return {(0, 0): "0", (1, 0): "P", (0, 1): "L", (1, 1): "R"}[
        abs(p[0]), abs(p[1])]


def joined(slots):
    """Enumerate stars by their centers and paths by their middle slots."""
    masses = [plus(*slot) for slot in slots]
    integrals = []
    counts = Counter()

    def add(p, q):
        name = "".join(sorted((label(p), label(q))))
        if name == "RR":
            assert p[0]*q[1] == p[1]*q[0]
        counts[name] += 1
        integrals.append(joined_pair(*p, *q))

    for i, j, h in permutations(range(4), 3):
        add(plus(slots[i][0], masses[j]), plus(slots[i][1], masses[h]))
    assert len(integrals) == 24
    for i, j, k1, k2 in permutations(range(4), 4):
        if i < j:
            for x in slots[i]:
                for y in slots[j]:
                    add(plus(x, masses[k1]), plus(y, masses[k2]))
    assert len(integrals) == 72
    return fsum(integrals), counts


def coefficients(z, fourth):
    def binary(x):
        e = exp(-x)
        v = J(x/2)
        X = 2*(1 - k(x)) + 3*v - 2*(1 - e)*z
        Y = X - v
        return 2*X + e*(6*X + 2*Y)

    def mean(x):
        return -(12 + 2*exp(-x) + 2*z*x*exp(-x))*(4*k(x) + 2)

    avg = bracket(lambda x: x*(2*(1-k(x)) + 3*J(x/2) - 2*z*(1-exp(-x))))
    alpha = -(2*avg + 2 + 8)/2
    F = 4*(bracket(binary) + bracket(mean) + fourth) + 8*alpha
    # Coefficient in 3 E[J(|a+l|^2/2)] at order |a|^2.
    h = -3*integrate(lambda t: integrate(
        lambda s: s/(2*(1+t*s/2)**3)))
    G = -2*(1+h-2*z) + 2 - 4*z - 8*z
    return F, G, (F - 2*G)/64


def check():
    zero, p, l = (0, 0), (1, 0), (0, 1)
    mp, ml = (-1, 0), (0, -1)
    A = ((zero, l), (ml, p), (mp, zero), (zero, zero))
    B = ((zero, p), (mp, zero), (zero, l), (ml, zero))
    a, count_a = joined(A)
    b, count_b = joined(B)
    order = "00 0L 0P 0R LP PP LL RR LR PR".split()
    print("   ", " ".join(order))
    for name, count in (("A", count_a), ("B", count_b)):
        print(name, " ", " ".join(f"{count[t]:2}" for t in order))
    print("2A+B =", 2*a + b)
    for z in [0, 1, -1.23, 2.4]:
        f, g, gamma = coefficients(z, 2*a+b)
        print(f"z={z:6g}   F={f:12.8f}   G={g:12.8f}   "
              f"gamma={gamma:.15f}   diff={gamma-21/32:+.2e}")
        assert abs(f - (44 - 16*z)) < 1e-10
        assert abs(g - (1 - 8*z)) < 1e-10
        assert abs(gamma - 21/32) < 1e-12


if __name__ == "__main__":
    for n in (20, 28):
        print("Nodes per interval:", n)
        nodes = tuple(gauss_legendre(n))
        joined_pair.cache_clear()
        check()
