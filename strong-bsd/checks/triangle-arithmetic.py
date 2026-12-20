"""Small exact checks for selmer-triangle.md. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, gcd, isqrt, prod

N = 767_228_811
LIMIT = 300_000_000
PRIMES = (43, 59, 83)
WEIGHT = 1 << 62
COEFF = 1 << 40
RECORDED = (
    (2537, 4611685606086253556, 804528587594073546410071786328),
    (3569, 4611685725317421144, 2713241391283351684628004579648),
)


def mul_theta(a):
    x, y, z = a
    return -3042*z, x-880*z, y+2*z


def det(a, b, c):
    return sum(a[i]*(b[(i+1) % 3]*c[(i+2) % 3] - b[(i+2) % 3]*c[(i+1) % 3])
               for i in range(3))


def small_checks():
    large = 255_742_937
    assert N == 3*large and all(large % i for i in range(2, isqrt(large)+1))
    b2, b4, b6, b8 = -4, 440, 1521, -49921
    assert b2*b6-b4*b4 == 4*b8
    assert -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6 == -N
    c6 = -b2**3+36*b2*b4-216*b6
    assert [pow(-c6, (p-1)//2, p) for p in (3, large)] == [2, 1]
    a, b, c = -2, 880, 3042
    assert a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c == -4*N
    assert c % 4 == 2 and a % 2 == b % 2 == 0

    local = {2:-2, 5:1, 7:0}
    for p, trace in local.items():
        assert p-sum((y*y+y-x**3+x*x-220*x-380) % p == 0
                     for x in range(p) for y in range(p)) == trace
    for ell in (2, 3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163):
        assert any(p != ell and all((x*x-t*x+p) % ell for x in range(ell))
                   for p, t in local.items())

    g = (29061, 18316, 48)
    assert tuple(x % 4 for x in g) == (1, 0, 0)
    M = (g, mul_theta(g), mul_theta(mul_theta(g)))
    assert det(*M) == -prod(PRIMES)*218001**2
    pairs = list(combinations(range(3), 2))
    assert gcd(*(M[i][j]*M[k][l]-M[i][l]*M[k][j]
                 for i, k in pairs for j, l in pairs)) == 1

    for p, t, label in zip(PRIMES, (10, 44, 6), (2, 3, 1)):
        assert N % p and p % 8 == 3
        assert [x for x in range(p) if not (x**3+a*x*x+b*x+c) % p] == [t]
        assert (g[0]+g[1]*t+g[2]*t*t) % p == 0
        e = t*pow(2, -1, p) % p
        assert e not in (0, 1)
        assert sum((pow(x-e, (p-1)//2, p)==p-1) << x for x in (0, 1)) == label
        assert pow(-N, (p-1)//2, p) == p-1
    d, x, y = 59*83, 114723, 91550253
    assert y*y == 4*x**3-4*d*x*x+880*d*d*x+1521*d**3

    xs = []
    for h in range(1, 6):
        for k in range(-24, 25):
            t = 4*k**3-4*k*k*h*h+880*k*h**4+1521*h**6
            if t >= 0 and gcd(k, h)==1 and isqrt(t)**2==t:
                xs.append((k, h, isqrt(t)))
    assert xs == [(0, 1, 39), (1, 1, 49)]
    print("Discriminants, norm, minors, localizations, twist point and height search passed")


# Enclose pi using the alternating arctangent series.
def arctan(q):
    s = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(32))
    return s, s+F(1, 65*q**65)


a0, a1 = arctan(5)
b0, b1 = arctan(239)
pi0, pi1 = 16*a0-4*b1, 16*a1-4*b0


def sqrt_bounds(x):
    x = F(x)
    den = 10**40
    n = isqrt(x.numerator*den**2//x.denominator)
    return F(n, den), F(n+1, den)


def geometric(d):
    r0, r1 = sqrt_bounds(N)
    t0, t1 = 2*pi0/(r1*d), 2*pi1/(r0*d)
    assert 0 < t0 < t1 < 1
    def poly(t, k):
        return sum((-t)**i/factorial(i) for i in range(k+1))
    q = int(WEIGHT*poly(t1, 3))
    assert q == int(WEIGHT*poly(t0, 4)) and 0 < q < WEIGHT-2
    return q, t0


def exp_upper_neg(x):
    return 1/sum(x**j/factorial(j) for j in range(70))


def error(d):
    q, t = geometric(d)
    L = LIMIT
    assert L*exp_upper_neg(F(20)) < 1
    root0, root1 = sqrt_bounds(L)
    rounding = F(L, COEFF) + F(4*21*root1, WEIGHT-q-1)
    tail = exp_upper_neg(t*L)*((L+1/t)*21+1/t+2/(L*t*t))/root0
    return rounding+tail


def check_total(d, weight, total):
    assert weight == geometric(d)[0]
    y = F(total, WEIGHT*COEFF)
    r = error(d)
    lo, hi = sqrt_bounds(d)
    # The two bounds for Omega come from the AGM enclosure in triangle-check.cc.
    bounds = [2*s*v/z for s in (lo, hi) for v in (y-r, y+r)
              for z in (F(998969365459, 10**12), F(998969365460, 10**12))]
    lower, upper = min(bounds), max(bounds)
    print("D", d, "enclosure (display rounded)", float(lower), float(upper))
    left = -(-lower.numerator//lower.denominator)
    right = upper.numerator//upper.denominator
    assert left == right
    assert ((d == 2537 and right == 16 and F(15972, 1000) < lower
             and upper < F(16028, 1000)) or
            (d == 3569 and right == 64 and F(63726, 1000) < lower
             and upper < F(64274, 1000)))
    print("D", d, "unique integer", right)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    import sys
    import re
    small_checks()
    if len(sys.argv) == 2:
        with open(sys.argv[1], encoding="utf-8") as stream:
            text = stream.read()
        found = re.findall(r"^D=(\d+) W=(\d+) total=(-?\d+)$", text, re.M)
        assert tuple(tuple(map(int, row)) for row in found) == RECORDED
        print("Both regenerated totals match the recorded values")
    elif len(sys.argv) > 2:
        raise SystemExit("Use a single optional triangle-check output file.")
    else:
        print("Using recorded totals. Supply triangle-check output to compare them.")
    for row in RECORDED:
        check_total(*row)
