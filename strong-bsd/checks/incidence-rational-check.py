"""Exact checks on the split lattice sum of incidence-rational-mean.md.

The two roots are 0 and p^h. Enumerate every root until the two separated
root disks give a geometric tail. This includes directions reducing to a
double root and directions in a deeper disk of one of the two roots.
"""
from fractions import Fraction as Q


def valuation(a, p):
    assert a
    n = 0
    while a % p == 0:
        n += 1
        a //= p
    return n


def check(p, h):
    l, g = Q(1, p), Q(p, p+1)
    top = h + 3
    roots = (0, p**h)
    max_depth = 2*top + h
    # The quadratic is monic, so the infinity disk contains no roots.
    values = [None]
    for k in range(1, max(2*h, max_depth-1)+1):
        prev = [0] if k == 1 else values[-1]
        lifts = [x + a*p**(k-1) for x in prev for a in range(p)]
        values.append([x for x in lifts if x*(x-p**h) % p**k == 0])
        if k > 2*h:
            assert len(values[-1]) == 2*p**h
    initial = (1 + sum(l**k * len(values[k]) for k in range(1, 2*h+1))
               + 2*p**h * l**(2*h+1)/(1-l))/(1-l)
    count = 0
    for w in range(p**top):
        if w in roots:
            continue
        A, B = (valuation(w-root, p) for root in roots)
        d = A+B
        assert 2*min(A, B) == min(2*h, d)
        total = initial
        for j in range(1, d+1):
            end = max(2*h+1, j+h)
            for k in range(j, end):
                total += l**(k-j) * sum((x-w) % p**j == 0 for x in values[k])
            packets = sum((w-root) % p**j == 0 for root in roots)
            total += l**(end-j) * p**h * packets/(1-l)
        U = g/l * ((1-l)**2*total - (1-l)*(d+1) - 2*l)
        assert U == g*(1-l)**2*A*B/l, (p, h, w, U)
        count += 1
    print("p", p, "root separation", h, "exact split sums", count)
    return count


if __name__ == "__main__":
    total = sum(check(p, h) for p, n in ((3, 3), (5, 2)) for h in range(n+1))
    print("total", total)
