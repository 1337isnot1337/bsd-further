"""An additive-reduction pairing for the three-twist example."""
from fractions import Fraction as F
from math import isqrt

D = 59*83
P = (F(114723), F(91550253, 2))
Q = (F(-1275291, 169), F(8934137331, 4394))


def check(A):
    x, w = A
    assert w*w == x**3-D*x*x+220*D*D*x+F(1521*D**3, 4)
    return A


def neg(A):
    if A is not None:
        return A[0], -A[1]


def add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    if A == neg(B):
        return None
    x, y = A
    u, v = B
    l = ((3*x*x-2*D*x+220*D*D)/(2*y) if A == B else (y-v)/(x-u))
    z = l*l + D - x - u
    return check((z, -y+l*(x-z)))


def den(A):
    d = isqrt(A[0].denominator)
    assert d*d == A[0].denominator
    return d


def red(r, p):
    return r.numerator*pow(r.denominator, -1, p) % p


def bit(x, p):
    v = pow(red(x, p), (p-1)//2, p)
    assert v
    return int(v == p-1)


def pair(A, B, S):
    lift = F(den(add(B, neg(S)))*den(add(A, neg(S))),
             den(add(add(B, A), neg(S)))*den(S))
    details = []
    for q in (59, 83):
        def t(R):
            x, w = R
            assert red(x, q) and red(w, q)
            return red(x/w, q)
        a, b, z = t(A), t(B), t(S)
        section = F((b-z+a)*z, (b-z)*(z-a))
        value = lift*section
        details.append((q, a, b, z, red(lift, q), red(section, q),
                        red(value, q), bit(value, q)))
    return lift, details, details[0][-1] ^ details[1][-1]


def at_good_prime(S, lift):
    p = 43

    def point(R):
        return red(R[0], p), red(R[1], p)

    def slope(A, B):
        x, y = A
        u, v = B
        if A == B:
            return (3*x*x-2*D*x+220*D*D)*pow(2*y, -1, p) % p
        return (y-v)*pow(x-u, -1, p) % p

    def plus(A, B):
        t = slope(A, B)
        x, y = A
        a = (D+t*t-x-B[0]) % p
        return a, (-y+t*(x-a)) % p

    def minus(A, B):
        return plus(A, (B[0], -B[1] % p))

    def line(A, B):
        x, y = A
        u, v = point(Q)
        return (v-y-slope(A, B)*(u-x)) % p

    assert point(P) == point(Q) == (42, 14)
    h = point(S)
    chord = line(h, minus(h, point(P)))
    for A in ((6, 1), (37, 41)):
        x, w = A
        assert red(w*w-x**3+D*x*x-220*D*D*x-F(1521*D**3, 4), p) == 0
        assert plus(A, A) == point(P)
        R = minus(h, A)
        tangent = line(R, R)
        yield tangent, chord, red(lift, p), bit(lift*F(tangent, chord), p)


def main():
    check(P)
    check(Q)
    for t, expect in [(3, [0, 1]), (4, [1, 1])]:
        assert (t**3-2*t*t+880*t+3042) % 7 == 0
        bits = [bit(A[0]-F(D*t, 2), 7) for A in (P, Q)]
        assert bits == expect
        print("Root", t, "modulo seven, bits", bits)
    tests = 0
    for A, B in ((P, Q), (Q, P), (P, P), (Q, Q)):
        S = A
        for j in range(2, 6):
            S = add(S, A)
            if S in (A, B, add(A, B)):
                continue
            lift, details, x = pair(A, B, S)
            assert x == int(A != B)
            if A == P and B == Q and j == 2:
                assert lift == F(82071413, 11809982637)
                assert details == [(59, 34, 27, 9, 8, 32, 20, 0),
                                   (83, 25, 35, 50, 12, 54, 67, 1)]
                print("Lift", lift, "local data", details)
            if A == P and B == Q and j >= 3:
                rows = list(at_good_prime(S, lift))
                if j == 3:
                    assert rows == [(9, 32, 6, 1), (1, 32, 6, 1)]
                for _, _, _, b in rows:
                    assert (b ^ details[0][-1], b ^ details[1][-1]) == (0, 1)
                print("Translate", j, "bits at 43, 59, 83", rows[0][-1],
                      details[0][-1], details[1][-1])
            tests += 1
    assert tests == 14
    print("Passed", tests, "translated sections, pairing matrix [[0, 1], [1, 0]]")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    main()
