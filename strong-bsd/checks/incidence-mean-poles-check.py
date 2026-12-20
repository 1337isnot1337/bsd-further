"""Rational bounds on local zero displacements in incidence-mean-poles.md."""
from fractions import Fraction as Q
from math import comb, factorial


def central_trinomial(n):
    return sum(comb(n, 2*j)*comb(2*j, j) for j in range(n//2+1))


def at_center(coefs):
    x, y = Q(24218, 100000), Q(49880, 100000)
    a, b = Q(0), Q(0)
    for j in reversed(range(len(coefs))):
        a, b = a*x-b*y+Q(coefs[j], factorial(j)), a*y+b*x
    return a, b


def check(label, coefs):
    a, b = at_center(coefs[:25])
    c, d = at_center(coefs[1:26])
    assert a*a+b*b > Q(3, 20)**2
    assert c*c+d*d < 50**2
    print(label, "1000 times partial value, floors", (1000*a)//1, (1000*b)//1)


if __name__ == "__main__":
    T = [central_trinomial(n) for n in range(27)]
    d = [T[n+1]-T[n] for n in range(26)]
    check("exp(s) J / 4", [Q(T[n]*d[n], 2) for n in range(26)])
    for k in (-3, -1, 0, 1, 3):
        check(f"exp(s) (-I+({k})J/4)", [Q(d[n]*(k*T[n]-d[n]), 2) for n in range(26)])
    # Absolute coefficient bounds for values and first derivatives are
    # 5 and 45 times 9^n before division by n!.
    x = 9*Q(14, 25)
    assert x/26 < Q(1, 5)
    assert 45*x**25/factorial(25)*Q(5, 4) < Q(1, 100000)
    assert sum(x**j/factorial(j) for j in range(25))+Q(1, 100000) < 160
    assert Q(1, 100000)+Q(51, 10000)+Q(405*160, 2*10**8) < Q(1, 100)
    print("disk displacement bounds passed")
