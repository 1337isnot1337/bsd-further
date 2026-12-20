"""Check the binary linear algebra of selmer-recovery.md, Python 3.10+.

Each vector is represented by the bits of a nonnegative integer. The test
oracle computes the restricted form on the common kernel from scratch.
No Galois, Selmer, or analytic inputs are evaluated by this script.
"""
from functools import cache
from itertools import combinations, product
from random import Random


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x ^= y


def dot(a, b):
    return (a & b).bit_count() & 1


def column(V, a):
    return sum(dot(v, a) << i for i, v in enumerate(V))


def combination(V, a):
    x = 0
    for i in bits(a):
        x ^= V[i]
    return x


def restrict(B, V):
    return tuple(column(V, combination(B, v)) for v in V)


def add(A, B):
    assert len(A) == len(B)
    return tuple(x ^ y for x, y in zip(A, B))


def alternating(n, x):
    A = [0] * n
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if x >> k & 1:
            A[i] |= 1 << j
            A[j] |= 1 << i
    return tuple(A)


def row_basis(rows):
    rows = list(rows)
    i = 0
    for k in range(max(rows, default=0).bit_length()):
        j = next((h for h in range(i, len(rows)) if rows[h] >> k & 1), None)
        if j is None:
            continue
        rows[i], rows[j] = rows[j], rows[i]
        for j in range(len(rows)):
            if j != i and rows[j] >> k & 1:
                rows[j] ^= rows[i]
        i += 1
    return tuple(rows[:i])


def pivots(V):
    return tuple(v & -v for v in V)


@cache
def inverse(A):
    n = len(A)
    M = row_basis(a | (1 << (n + i)) for i, a in enumerate(A))
    if pivots(M) != tuple(1 << i for i in range(n)):
        return None
    return tuple(x >> n for x in M)


@cache
def oracle(A, labels):
    """One if the labels are independent and the restriction is nonsingular."""
    m = len(A)
    rows = row_basis(labels)
    if len(rows) < len(labels):
        return 0
    p = pivots(rows)
    K = tuple((1 << i) | sum(y for x, y in zip(rows, p) if x >> i & 1)
              for i in range(m) if (1 << i) not in p)
    return int(len(row_basis(restrict(A, K))) == len(K))


def recover(n, odd, pair, single, J):
    """Only the indicated bits, n, dimension parity, and shift J are inputs."""
    out = [0] * (n + odd)
    for i, j in combinations(range(n), 2):
        value = pair(1 << i, 1 << j)
        out[i] |= value << j
        out[j] |= value << i
    if odd:
        for i in range(n):
            value = single(1 << i)
            out[i] |= value << n
            out[n] |= value << i
    V = row_basis(x & ((1 << n) - 1) for x in out)
    idx = pivots(V) + ((1 << n,) if odd else ())
    A = inverse(restrict(out, idx))
    assert A is not None
    if odd:
        A = tuple(x & ((1 << len(V)) - 1) for x in A[:-1])
    return V, add(A, restrict(J, V))


@cache
def shifted(F, a, b):
    return tuple(row ^ ((a >> i & 1) * b) ^ ((b >> i & 1) * a)
                 for i, row in enumerate(F))


def trial(V, B, J, label):
    n, m = len(J), len(V)
    F = add(B, restrict(J, V))
    border = (column(V, label),) if m % 2 else ()
    if not oracle(F, border):
        return 0

    def pair(a, b):
        x, y = column(V, a), column(V, b)
        result = 1 ^ oracle(shifted(F, x, y), border)
        # Cross-check with two extra localization conditions.
        assert result == oracle(F, border + (x, y))
        return result

    def single(a):
        x = column(V, a)
        result = 1 ^ oracle(F, (border[0] ^ x,))
        assert result == oracle(F, (x,))
        return result

    assert recover(n, m % 2, pair, single, J) == (V, B)
    return 1


def label_checks(n, spaces, Jlist):
    """Enumerate response words for every candidate of a given dimension."""
    comparisons = 0
    for m in range(1, n+1):
        labels = tuple(range(1 << n)) if m % 2 else (None,)
        length = len(Jlist)*len(labels)
        words = []
        for V in spaces:
            if len(V) != m:
                continue
            shifts = [restrict(J, V) for J in Jlist]
            borders = [(column(V, x),) if m % 2 else () for x in labels]
            for k in range(1 << (m*(m-1)//2)):
                B = alternating(m, k)
                word = 0
                for Z, border in product(shifts, borders):
                    word = 2*word + oracle(add(B, Z), border)
                assert 12*word.bit_count() >= 5*length
                for previous in words:
                    assert 24*(word ^ previous).bit_count() >= 5*length
                    comparisons += 1
                words.append(word)
    print(f"n={n}, {comparisons} same-dimension distance bounds")


def cochain_correction(n):
    """The diagonal and unordered-pair terms of (2) at a transposition."""
    for label, x, y in product(range(1 << n), repeat=3):
        diagonal = dot(label, x & y)
        off_diagonal = 0
        for i, j in combinations(bits(label), 2):
            off_diagonal ^= ((x >> i) & (y >> j) ^ (x >> j) & (y >> i)) & 1
        assert diagonal ^ off_diagonal == dot(label, x) * dot(label, y)
    print(f"{1 << (3*n)} cochain corrections passed")



def exhaustive(n):
    spaces = {row_basis(rows) for rows in product(range(1 << n), repeat=n)}
    spaces.discard(())
    cases = hits = 0
    Jlist = [alternating(n, j) for j in range(1 << (n*(n-1)//2))]
    label_checks(n, spaces, Jlist)
    for V in spaces:
        m = len(V)
        labels = range(1 << n) if m % 2 else (None,)
        for k in range(1 << (m*(m-1)//2)):
            B = alternating(m, k)
            count = sum(trial(V, B, J, label) for J in Jlist for label in labels)
            assert 5*count >= len(Jlist)*len(labels)
            cases += 1
            hits += count
    print(f"n={n}, {len(spaces)} nonzero subspaces, {cases} input forms, {hits} reconstructions")


def random_checks():
    rng = Random(1088)
    hits = 0
    for n in (5, 6, 7, 8, 10, 12):
        for _ in range(180):
            V = ()
            while not V:
                V = row_basis(rng.getrandbits(n) for _ in range(rng.randrange(1, n+3)))
            m = len(V)
            B = alternating(m, rng.getrandbits(m*(m-1)//2))
            for _ in range(32):
                J = alternating(n, rng.getrandbits(n*(n-1)//2))
                label = rng.getrandbits(n)
                if trial(V, B, J, label):
                    hits += 1
                    break
            else:
                raise ValueError("no invertible test in 32 trials")
        shifted.cache_clear()
        oracle.cache_clear()
        inverse.cache_clear()
    print(f"{hits} larger reconstructions passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for dim in range(1, 5):
        exhaustive(dim)
    cochain_correction(6)
    random_checks()
