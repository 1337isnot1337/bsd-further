"""Finite checks for tor-coefficients.md, with actual prime counts.

The odd square factors for successful twists are set to 1 modulo eight.
The unmeasured higher bits for the failed tests are omitted as in (5).
"""
from math import isqrt, prod
from random import Random


def legendre(a, p):
    x = pow(a, (p-1)//2, p)
    assert x
    return 1 if x == 1 else -1


def count(q):
    return q+1+sum(legendre(f, q) for x in range(q)
                   if (f := (x**3+x*x-25*x+39) % q))


def bit(q):
    t = pow(q-2, (q+1)//4, q)
    assert (t*t+2) % q == 0
    return int(legendre(4+3*t, q) < 0)


def transform(a):
    # All signed character sums, with no division by the size.
    a = a.copy()
    j = 1
    while j < len(a):
        for b in range(0, len(a), j*2):
            for r in range(b, b+j):
                a[r], a[r+j] = a[r]+a[r+j], a[r]-a[r+j]
        j *= 2
    return a


def v2(n):
    return (abs(n) & -abs(n)).bit_length()-1 if n else 999


def test(primes, orders):
    k = len(primes)
    assert k % 2 == 0
    zero = [0]*(1 << k)
    main, exact, other = zero.copy(), zero.copy(), zero.copy()
    signs = [1 if (-orders[q]//2) % 4 == 1 else -1 for q in primes]
    for j in range(1 << k):
        if j.bit_count() % 2:
            continue
        f = [p for i, p in enumerate(primes) if j >> i & 1]
        missing = [p for p in primes if p not in f]
        b = prod(f)
        e = sum(map(bit, f)) % 2
        for both in (True, False):
            d = b*817 if both else b
            omitted = missing if both else missing+[19, 43]
            # z_0 representatives sufficient after multiplying by the
            # corrected factors and reducing v(D) modulo eight.
            prim = 4 if both else e
            value = (1 << len(f))*prim*prod(-orders[q]+2*(1-legendre(d, q))
                                           for q in omitted)
            norm, rem = divmod(value, 1 << (k+2))
            assert rem == 0
            if both:
                exact[j] = norm
                main[j] = (-1)**(len(f)//2)
                for i, q in enumerate(primes):
                    if q not in f:
                        main[j] *= signs[i]*legendre(817, q)
                    else:
                        main[j] *= prod(legendre(q, r) for r in primes if r != q)
                assert (exact[j]-main[j]) % 4 == 0
            else:
                other[j] = norm
                assert norm % 8 == 4*e*(legendre(b, 19) == 1)*(legendre(b, 43) == -1)

    for arr in (main, exact, other):
        # Check the fast calculation against direct sums on small cubes.
        vals = transform(arr)
        if k <= 4:
            assert vals == [sum(x*(-1)**((i & a).bit_count()) for i, x in enumerate(arr))
                            for a in range(1 << k)]
    h, v, y = map(transform, (main, exact, other))
    assert all(abs(x) in (0, 1 << (k//2)) for x in h)
    assert len({(x-z) % 8 for x, z in zip(v, h)}) == 1
    assert len({x % 8 for x in y}) == 1
    if k >= 6:
        assert all((x-z) % 8 == 0 for x, z in zip(v, h))
        assert all(x % 8 == 0 for x in y)
    # The character on {19,43} can be chosen independently.
    m = min(v2(2*(x+s*z)) for s in (1, -1) for x, z in zip(v, y))
    assert m >= min(4, 1+k//2) and (k > 4 or m == 1+k//2)
    return 2 << k


def main():
    rng = Random(1088)
    primes = [p for p in range(3, 609, 8)
              if all(p % q for q in range(2, isqrt(p)+1)) and legendre(17, p) == -1]
    orders = {p: count(p) for p in primes+[19, 43]}
    assert all(orders[q] % 4 == 2 for q in primes)
    assert (orders[19], orders[43]) == (28, 40)
    runs = total = 0
    for k in range(0, 11, 2):
        for _ in range(12 if k else 1):
            total += test(rng.sample(primes, k), orders)
            runs += 1
    print("Prime sets", runs, "character sums", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    main()
