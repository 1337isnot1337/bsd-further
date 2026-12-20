"""Integer verification of the class group bound in triangle-descent.md."""
from math import gcd

B = 16000


def f(x):
    return x**3 - 2*x*x + 880*x + 3042


def sieve(bound):
    prime = bytearray([1])*(bound+1)
    for n in range(2, bound+1):
        if prime[n]:
            yield n
            for j in range(n*n, bound+1, n):
                prime[j] = 0


def prove(size):
    # Minkowski (4/pi) * (6/27) * sqrt(4N), using pi > 31/10.
    assert 40**2*36*4*767228811 < (31*27*B)**2
    vals = [abs(f(x)) for x in range(-size, size+1)]
    rows = [0]*len(vals)
    idx = {}
    pivots = {}

    def add(row):
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                return
            row ^= pivots[i]

    for p in sieve(B):
        roots = [a for a in range(p) if f(a) % p == 0]
        for a in roots:
            bit = 1 << len(idx)
            idx[(p, a)] = bit
            for i in range((a+size) % p, len(vals), p):
                v = vals[i]
                assert v and v % p == 0
                while v % p == 0:
                    v //= p
                    rows[i] ^= bit
                vals[i] = v
        if len(roots) == 3:
            add(sum(idx[p, a] for a in roots))
        if p == 2:
            assert roots == [0]
            add(idx[2, 0])
        if p == 3:
            assert len(roots) == 2
            for a in roots:
                if (3*a*a-4*a+880) % 3:
                    add(idx[p, a])
    assert (len(idx), len(pivots)) == (1792, 270)
    print("Degree-one ideals", len(idx), "rational rows", len(pivots))
    smooth = 0
    for v, row in zip(vals, rows):
        if v == 1:
            smooth += 1
            add(row)
    assert (smooth, len(pivots)) == (5191, 1771)
    print("Smooth rows", smooth, "rank", len(pivots))
    primes = list(sieve(B))
    extra = []
    for (p, r), bit in idx.items():
        if p < 8 or bit.bit_length()-1 in pivots:
            continue
        for b in range(1,128):
            a = (r*b+p//2) % p - p//2
            if gcd(a,b) != 1:
                continue
            n = abs(a**3-2*a*a*b+880*a*b*b+3042*b**3)
            row = 0
            for q in primes:
                if q > p or n == 1:
                    break
                while n % q == 0:
                    n //= q
                    row ^= idx[q,a*pow(b,-1,q) % q]
            if n == 1 and row.bit_length() == bit.bit_length():
                add(row)
                extra.append((a,b))
                break
    free = [x for x, bit in idx.items() if bit.bit_length()-1 not in pivots]
    assert len(extra) == 18 and free == [(3, 1), (7, 2), (7, 3)]
    print("Extra linear forms", len(extra), "final rank", len(pivots))
    print("Nonpivot ideals", free)
    return len(idx)-len(pivots)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    assert prove(80000) == 3
