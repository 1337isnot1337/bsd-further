"""Verify the cubic class group bound by induction on p, using only integers."""
from math import gcd


def f(x, b=1):
    return x**3 - 2*x*x*b + 880*x*b*b + 3042*b**3


def primes(bound):
    prime = bytearray([1])*(bound+1)
    for n in range(2, bound+1):
        if prime[n]:
            yield n
            for j in range(n*n, bound+1, n):
                prime[j] = 0


def good(a, b, p, earlier):
    if gcd(a, b) != 1:
        return False
    n = abs(f(a, b))
    assert n and n % p == 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    if v % 2 == 0:
        return False
    for q in earlier:
        if n < p:
            return True
        if q*q > n:
            return False
        while n % q == 0:
            n //= q
    return n < p


def main():
    # (4/pi) * (6/27) * sqrt(4N), using pi > 31/10.
    bound = 16000
    assert 40**2*36*4*767228811 < (31*27*bound)**2
    earlier = []
    small = {}
    count = 0
    for p in primes(bound):
        roots = [a for a in range(p) if f(a) % p == 0]
        if p <= 7:
            small[p] = roots
        else:
            for r in roots:
                count += 1
                assert any(good((r*b) % p + k*p, b, p, earlier)
                           for b in range(1, 7)
                           for k in (0, -1, 1, -2, -3)), (p, r)
        earlier.append(p)
    print(small, "large roots", count)
    assert small == {2: [0], 3: [0, 1], 5: [], 7: [2, 3, 4]}
    assert count == 1786


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    main()
