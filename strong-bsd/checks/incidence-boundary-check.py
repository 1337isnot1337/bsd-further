"""Exact arithmetic in the simple zero test of incidence-boundary.md."""
from fractions import Fraction as Q
from math import comb, factorial


def trinomial(n):
    return sum(comb(n, 2*j)*comb(2*j, j) for j in range(1+n//2))


def main():
    k = 24
    x, y, radius = Q(24218, 100000), Q(49880, 100000), Q(1, 10000)
    assert x*x + y*y < (Q(5, 9)-radius)**2
    vals = []
    for derivative in (0, 1):
        re = im = 0
        for j in range(k, -1, -1):
            a = Q(trinomial(j+derivative)**2, factorial(j))
            re, im = a + x*re - y*im, y*re + x*im
        vals.append((re, im))

    tail = Q(9*5**(k+1), factorial(k+1)) / (1-Q(5, k+2))
    assert tail < Q(1, 1000000)
    a, b = vals[0]
    c, d = vals[1]
    assert a*a+b*b < Q(1, 100000)**2
    assert c*c+d*d > 4**2
    assert Q(11, 1000000) + 81*3**5*radius**2/2 < 3*radius
    print("Degree 24 and geometric tails prove the strict linear-term bound.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
