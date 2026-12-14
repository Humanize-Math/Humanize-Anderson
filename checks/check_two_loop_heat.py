"""Exact, standard-library check of the heat-kernel contractions in Section 9.

Run python check_two_loop_heat.py. The main routine generates connected Gaussian
Wick pairings of ordered slots. No list of tree multiplicities is used as input.
Scalar answers are linear combinations of 1 and logs of primes over Q.
Put I_* = 1. The Z calculation below is the derivative along Z = z times I.
This checks finite contractions. It does not check the analytic error estimates.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


class LogSum:
    """An element of Q + sum_p Q log(p), stored in reduced form."""

    def __init__(self, value=0):
        self.data = {1: Q(value)} if value else {}

    def __add__(self, other):
        if not isinstance(other, LogSum):
            other = LogSum(other)
        out = LogSum()
        for p in set(self.data) | set(other.data):
            z = self.data.get(p, 0) + other.data.get(p, 0)
            if z:
                out.data[p] = z
        return out

    __radd__ = __add__

    def __mul__(self, scalar):
        out = LogSum()
        if scalar:
            out.data = {p: v * Q(scalar) for p, v in self.data.items()}
        return out

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __truediv__(self, scalar):
        return self * (1 / Q(scalar))

    def __eq__(self, other):
        return not (self - other).data

    def __repr__(self):
        items = []
        for p, z in sorted(self.data.items()):
            items.append(str(z) + (f"*log({p})" if p != 1 else ""))
        return (" + ".join(items) or "0").replace("+ -", "- ")


def log(x):
    x = Q(x)
    assert x > 0
    ans = LogSum()
    for n, sign in ((x.numerator, 1), (x.denominator, -1)):
        p = 2
        while n > 1:
            while n % p == 0:
                ans.data[p] = ans.data.get(p, 0) + sign
                n //= p
            p += 1
    return ans


def pairings(items):
    if not items:
        yield ()
        return
    for j in range(1, len(items)):
        for rest in pairings(items[1:j] + items[j+1:]):
            yield ((items[0], items[j]),) + rest


def reachable(graph, start):
    comp, todo = set(), [start]
    while todo:
        i = todo.pop()
        if i not in comp:
            comp.add(i)
            todo.extend(graph[i])
    return comp


@lru_cache(None)
def trees(k):
    """Vertex i carries d_i ordered Gaussian occurrences. Join paired ends.

    For every gap between consecutive occurrences, split the vertex at that
    gap. The component on its left gives exactly the exterior momentum legs
    for that heat propagator. Return the list of subsets of exterior legs.
    """
    out = []
    for deg in product(range(1, k), repeat=k):
        if sum(deg) != 2 * (k - 1):
            continue
        occ = tuple((i, j) for i in range(k) for j in range(deg[i]))
        for bonds in pairings(occ):
            graph = [set() for _ in range(k)]
            for (i, _), (j, _) in bonds:
                graph[i].add(j)
                graph[j].add(i)
            if len(reachable(graph, 0)) != k:
                continue
            gaps = []
            for i, d in enumerate(deg):
                for j in range(1, d):
                    def label(occurrence):
                        a, b = occurrence
                        return k if a == i and b >= j else a
                    cut = [set() for _ in range(k + 1)]
                    for u, v in bonds:
                        cut[label(u)].add(label(v))
                        cut[label(v)].add(label(u))
                    side = reachable(cut, i)
                    assert k not in side
                    gaps.append(tuple(2*a + b for a in range(k) for b in (0, 1)
                                      if (k if a == i and b == 1 else a) in side))
            assert len(gaps) == k - 2
            out.append(tuple(gaps))
    return tuple(out)


def momentum(legs, side):
    return tuple(sum(legs[i][j] for i in side) for j in range(len(legs[0])))


def split(legs, i, l):
    return legs[:2*i+1] + (l, tuple(-x for x in l)) + legs[2*i+1:]


def projected_sources(legs):
    """Integrands of W^1 at Z=0, including the zero-mass subtraction.

    Each term is kind J(x)=int_0^1 (k(tx)-1)dt/t, or
    kind E(x)=int_0^1 (exp(-tx)-1)dt/t with k(x)=(1-exp(-x))/x.
    The extra Gaussian variable in the last coordinate represents a join.
    """
    assert len(legs) == 4
    extended = tuple(p + (0,) for p in legs)
    l = (0,) * len(legs[0]) + (1,)
    for i in range(2):
        test = split(extended, i, l)
        for (gap,) in trees(3):
            *v, b = momentum(test, gap)
            d = Q(1, 1 + b*b)
            yield "J", tuple(v), d, d
    for p in legs:
        yield "E", p, Q(1), Q(-1)


def mean_constants():
    """Compute alpha_1 and G_1 from the (a,l;-l,-a) configuration."""
    legs = ((1, 0), (0, 1), (0, -1), (-1, 0))
    val, deriv = LogSum(), Q()
    for kind, (a, b), d, coef in projected_sources(legs):
        x = d * b*b
        val -= coef * log(1 + x)
        if kind == "J":
            deriv -= coef * a*a*d / (2*(1+x))
        else:
            val -= coef * x / (1+x)
            deriv -= coef * a*a*d * (2+x) / (2*(1+x)**2)
    # The matrix contribution in W^1 is -sum_p (1-exp(-|p|^2)) z.
    val_z = -sum(1-Q(1, (1+b*b)**2) for _, b in legs)
    deriv_z = -sum(a*a*Q(1, (1+b*b)**3) for a, b in legs)
    alpha0, f0 = -1, 8
    alpha1 = -(2*val + 2*alpha0**2 - f0*alpha0) / 2
    alpha1_z = -val_z
    beta_z = -2*deriv + 2*alpha0**2
    beta_z_z = -2*deriv_z + 4*alpha0 - f0
    return alpha1, alpha1_z, beta_z, beta_z_z


def laplace(legs, power):
    """Integral of W^1 against exp(-(1+power)x) dx, and its z term."""
    A = Q(1 + power)
    val = LogSum()
    for kind, (p,), d, coef in projected_sources(legs):
        B = d * p*p
        if B == 0:
            continue
        if kind == "J":
            val += coef * (1/A - (1/A + 1/B)*log(1 + B/A))
        else:
            val -= coef * log(1 + B/A) / A
    return val, -sum(1/A - 1/(A + p*p) for (p,) in legs)


def binary_and_mean():
    """Split each slot, assigning the other two in all orders."""
    legs = ((0,), (1,), (-1,), (0,), (0,), (0,))
    binary, binary_z = LogSum(), Q()
    for i in range(3):
        a, b = legs[2*i:2*i+2]
        for j in range(3):
            if j == i:
                continue
            h = 3 - i - j
            (p,) = momentum(legs, (2*i, 2*j, 2*j+1))
            for sub in ((a, (-p,)) + legs[2*j:2*j+2],
                        ((p,), b) + legs[2*h:2*h+2]):
                w, wz = laplace(sub, p*p)
                binary += w
                binary_z += wz
    mean, mean_z = LogSum(), Q()
    for (gap,) in trees(3):
        (r,) = momentum(legs, gap)
        # One mean per outer leg and the derivative of b^{-2}.
        for d, coeff in [(p*p, 1) for (p,) in legs] + [(0, 8)]:
            A = Q(1 + d)
            mean -= coeff * (log(1 + r*r/A)/(r*r) if r else 1/A)
            mean_z -= coeff * d / (A*(A+r*r))
    return binary, binary_z, mean, mean_z


def log_over_square(A, B, C, D):
    """Integral from 0 to 1 of log(A+B*u)/(C+D*u)^2 by parts."""
    A, B, C, D = map(Q, (A, B, C, D))
    assert min(A, A+B, C, C+D) > 0
    if D == 0:
        if B == 0:
            return log(A) / C**2
        return ((A+B)*log(A+B) - A*log(A) - B) / (B*C**2)
    if B*C == A*D:
        reciprocal = 1/(A*(C+D))
    else:
        reciprocal = (log((A+B)/A)-log((C+D)/C)) / (B*C - A*D)
    return (log(A)/C - log(A+B)/(C+D) + B*reciprocal) / D


def square(a, b, c, d):
    """Two heat parameters for propagator momenta a*p+b*l, c*p+d*l.

    After Gaussian integration and integrating the affine determinant in
    the earlier time, integrate first in the second heat parameter. The
    denominator from partial fractions is (c + b*(b*c-a*d)*u)^2.
    """
    if not c:
        if a:
            return square(c, d, a, b)
        if not b or not d:
            return LogSum(Q(1, 1+b*b+d*d))
        return log(Q((1+b*b)*(1+d*d), 1+b*b+d*d)) / (b*b*d*d)
    if c < 0:
        c, d = -c, -d
    def integral(A, B):
        return log_over_square(A, B, c, b*(b*c-a*d))
    return (integral(1+c*c+d*d, a*a+b*b+(a*d-b*c)**2)
            + integral(1, b*b) - integral(1, a*a+b*b)
            - integral(1+d*d, b*b))


def joined_fourth():
    legs = ((0, 0), (1, 0), (-1, 0), (0, 0), (0, 0), (0, 0))
    total = LogSum()
    cases = []
    for i in range(3):
        freq = split(legs, i, (0, 1))
        count = Counter()
        for first, second in trees(4):
            a, b = momentum(freq, first)
            c, d = momentum(freq, second)
            value = square(a, b, c, d)
            assert value == square(c, d, a, b)
            total += value
            def symbol(x, y):
                return {(0, 0): "0", (1, 0): "P", (0, 1): "L",
                        (1, 1): "R"}[abs(x), abs(y)]
            count["".join(sorted((symbol(a,b), symbol(c,d))))] += 1
        cases.append(count)
    assert cases[0] == cases[1]
    cols = "00 0L 0P 0R LP PP LL RR LR PR".split()
    print("tree counts", " ".join(cols))
    for label, count in zip(("A", "A", "B", "2A+B"), cases + [sum(cases, Counter())]):
        print(f"{label:>11}", " ".join(f"{count[p]:2}" for p in cols))
    return total


def main():
    assert len(trees(3)) == 6 and len(trees(4)) == 72
    alpha1, alpha1_z, g, g_z = mean_constants()
    binary, binary_z, mean, mean_z = binary_and_mean()
    joined = joined_fourth()
    t3, t3_z = binary + mean + joined, binary_z + mean_z
    F, F_z = 4*t3 + 8*alpha1, 4*t3_z + 8*alpha1_z
    print("                                         coefficient of z")
    for title, v, vz in (("alpha1", alpha1, alpha1_z), ("G1", g, g_z),
                         ("binary", binary, binary_z), ("mean", mean, mean_z),
                         ("joined", joined, 0), ("T3 correction", t3, t3_z),
                         ("F", F, F_z)):
        print(f"{title:>14}  {v!s:>55}   {vz!s:>7}")
    # X=(1/b+2*av Z)/d0 with d0=8 in the chosen units.
    coefficient = F - 2*g
    assert F_z - 2*g_z == 0, "matrix dependence remains"
    assert coefficient == 42, "mismatch in the scalar contraction"
    gamma = coefficient / 8**2
    print("d1/I_*^2 =", coefficient, "    gamma =", gamma)
    print("relative correction in lambda =", -gamma/2)


if __name__ == "__main__":
    main()
