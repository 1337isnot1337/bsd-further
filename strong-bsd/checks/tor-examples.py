"""Tests for tor-signs.md at level 1088. Python 3.10+ with cypari2."""
from fractions import Fraction
from math import prod, isqrt
from functools import cache

PLACES = (3, 11, 19, 43)
M = prod(PLACES)
# Prescribed point order for the three binary coordinates.
POINTS = ((-1, 8), (7, 16), (3, 0))


def local(q):
    def f(x):
        return (x**3 + x*x - 25*x + 39) % q

    def add(p, r):
        if p is None:
            return r
        if r is None:
            return p
        x, y = p
        u, v = r
        if x == u and (y+v) % q == 0:
            return None
        if x == u:
            t = (3*x*x + 2*x - 25)*pow(2*y, -1, q) % q
        else:
            t = (y-v)*pow(x-u, -1, q) % q
        xx = (t*t - 1 - x - u) % q
        return xx, (t*(x-xx) - y) % q

    points = [None] + [(x, y) for x in range(q) for y in range(q)
                       if f(x) == y*y % q]
    halves = {add(p, p) for p in points}
    kernel = set()
    for mask in range(8):
        p = None
        for j, (x, y) in enumerate(POINTS):
            if mask >> j & 1:
                p = add(p, (x % q, y % q))
        assert p in points
        if p in halves:
            kernel.add(mask)
    assert pow(8, (q-1)//2, q) == q-1
    return len(points), len(points)//len(halves), kernel


def supports():
    return [prod(q for i, q in enumerate(PLACES) if b >> i & 1)
            for b in range(1, 16) if b.bit_count() % 2 == 0]


def local_tests():
    places = {q: local(q) for q in PLACES}
    print("Local orders, two-indices, kernels", places)
    assert places == {3: (6, 2, {0, 2, 5, 7}), 11: (14, 2, {0, 2, 5, 7}),
                      19: (28, 4, {0, 5}), 43: (40, 4, {0, 7})}
    for d in supports():
        assert d % 8 == 1
        r = [q for q in PLACES if d % q == 0]
        strict = set.intersection(*(places[q][2] for q in r))
        e = sum(places[q][1].bit_length()-1 for q in r)
        k = e - (3-(len(strict).bit_length()-1))
        assert k == len(r)-1
        even = [i for i in range(1 << len(r)) if i.bit_count() % 2 == 0]
        rad = [i for i in even if all((i & j).bit_count() % 2 == 0 for j in even)]
        assert rad == [0, (1 << len(r))-1]
    return {q: places[q][0] for q in PLACES}


def valuations(x):
    assert x.denominator == 1
    n = abs(x.numerator)
    return (n & -n).bit_length()-1 if n else float("inf")


def modular_symbols():
    from cypari2 import Pari
    pari = Pari()
    pari.allocatemem(160_000_000, silent=True)
    pari("default(nbthreads,1)")
    curve = pari.ellinit([0, 1, 0, -25, 39])
    s = pari.msfromell(curve, 1)
    # S = x^+ / 2 as there are two real components. The Tamagawa product is 4.
    evaluate = pari("(s,d)->sum(a=1,d-1,if(gcd(a,d)==1,kronecker(d,a)*"
                    "mseval(s[1],s[2],[oo,a/d]),0))/8")
    @cache
    def value(d):
        assert d % 8 == 1
        return Fraction(str(evaluate(s, d)))
    return value


def epsilon(p):
    assert p % 8 == 3 and pow(17, (p-1)//2, p) == p-1
    t = pow(p-2, (p+1)//4, p)
    assert (t*t+2) % p == 0
    a = pow(4+3*t, (p-1)//2, p)
    assert a == pow(4-3*t, (p-1)//2, p) and a != 0
    return int(a == p-1)


def color_checks(value):
    primes = [p for p in range(3, 609, 8) if all(p % q for q in range(2, isqrt(p)+1))
              and pow(17, (p-1)//2, p) == p-1]
    tests = {(a,b) for a in (3, 11) for b in primes if a < b}
    tests.add((3, 11, 107, 131))
    count = 0
    for factors in sorted(tests):
        d = prod(factors)
        z = value(d)
        expected = sum(map(epsilon, factors)) % 2
        if expected:
            assert valuations(z) == len(factors), (factors, z)
            count += 1
        else:
            assert valuations(z) >= len(factors)+2, (factors, z)
    print("Inert primes", len(primes), "products", len(tests), "nonzero bits", count)
    print("Four factors", value(3*11*107*131))
    assert epsilon(3) == epsilon(163) == 0 and epsilon(11) == 1
    assert value(3*163) == 0
    other = value(19*43*3*163)
    print("Second full product", 19*43*3*163, other)
    assert valuations(other) == 4


def check(probes, orders):
    def bit(a, q):
        return 1 if pow(a, (q-1)//2, q) == 1 else -1

    def twisted(d, corrected):
        value = probes[d]
        for q in PLACES:
            if d % q:
                value *= q+1-orders[q]-2*bit(d, q)-corrected*(q-1)
        return value

    assert probes == {33: 4, 57: 0, 209: 0, 129: 0, 473: 0, 817: 4, 26961: 16}
    print("Primitive", {d: int(v) for d, v in probes.items()})
    for corrected in (False, True):
        values = {d: twisted(d, corrected) for d in supports()}
        assert all(valuations(x) >= 4 for x in values.values())
        print("Corrected", corrected, {d: int(v) for d, v in values.items()})
        first = {d for d, x in values.items() if valuations(x) == 4}
        assert first == ({817, M} if corrected else {33, M})
        coeffs = [sum(x*prod((-1 if a >> j & 1 else 1)
                            for j, q in enumerate(PLACES) if d % q == 0)
                      for d, x in values.items())/8 for a in range(8)]
        print("Coefficients", list(map(int, coeffs)))
        assert min(map(valuations, coeffs)) == 2
        assert coeffs == ([476, -392, -392, 476, 388, -472, -472, 388] if corrected
                          else [-8, 24, 24, -8, -28, 12, 12, -28])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    orders = local_tests()
    value = modular_symbols()
    check({d: value(d) for d in supports()}, orders)
    color_checks(value)
