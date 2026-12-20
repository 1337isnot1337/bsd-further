"""Exact matching and finite-module checks for leading-unit.md, section 8.

Run with Python 3.10 or later. No third-party packages are required.
"""

from functools import cache
from itertools import combinations_with_replacement, product
from random import Random


def matching_costs(r, plus, minus):
    """Minimum constant valuation at each degree, for all omitted vertices."""
    d = r + 2 * len(plus)
    n = d + (1 - r) % 2 + 2 * len(minus)
    blocks = {}
    for start, exponents in ((r, plus), (d + (1 - r) % 2, minus)):
        for i, value in enumerate(exponents):
            a = start + 2 * i
            blocks[a, a + 1] = value

    @cache
    def match(vertices):
        if not vertices:
            return {0: 0}
        i, *tail = vertices
        result = {}
        for j in tail:
            rest = tuple(t for t in tail if t != j)
            choices = [(1 + ((i < d) == (j < d)), 0)]
            if (i, j) in blocks:
                choices.append((0, blocks[i, j]))
            for degree, cost in match(rest).items():
                for extra_degree, extra_cost in choices:
                    k = degree + extra_degree
                    result[k] = min(result.get(k, float("inf")), cost + extra_cost)
        return result

    costs = [match(tuple(j for j in range(n) if i != j)) for i in range(n)]
    return [min((v for row in costs for e, v in row.items() if e <= k),
                default=float("inf")) for k in range(max(d, n - d) + 2)]


def check_matchings():
    lists = [s for size in range(3)
             for s in combinations_with_replacement((1, 2, 4), size)]
    cutoffs = 0
    for r, plus, minus in product(range(2, 6), lists, lists):
        dims = r + 2 * len(plus), (1 - r) % 2 + 2 * len(minus)
        table = matching_costs(r, plus, minus)
        for k, actual in enumerate(table):
            target = sum(sum(values[:max(0, (d - k) // 2)])
                         for values, d in zip((plus, minus), dims))
            if k < r - 1:
                target = float("inf")
            assert actual == target, (r, plus, minus, k, actual, target)
            cutoffs += 1
        recovered = tuple(table[r + 2*j] - table[r + 2*j + 1]
                          for j in range(len(plus)))
        assert recovered == plus[::-1]
    print(f"{4 * len(lists)**2} profiles, {cutoffs} degree cutoffs passed")


# A polynomial is a dictionary of integer coefficients indexed by (i,j) for x^i y^j.
def add(a, b, sign=1):
    result = a.copy()
    for k, v in b.items():
        result[k] = result.get(k, 0) + sign * v
    return {k: v for k, v in result.items() if v}


def multiply(a, b):
    result = {}
    for (i, j), c in a.items():
        for (r, s), d in b.items():
            t = i + r, j + s
            result[t] = result.get(t, 0) + c * d
    return result


def signed_pfaffians(matrix):
    @cache
    def pf(vertices):
        if not vertices:
            return {(0, 0): 1}
        result = {}
        for j in range(1, len(vertices)):
            minor = vertices[1:j] + vertices[j + 1:]
            term = multiply(matrix[vertices[0]][vertices[j]], pf(minor))
            result = add(result, term, (-1)**(j + 1))
        return result

    vertices = tuple(range(len(matrix)))
    return [[add({}, pf(vertices[:i] + vertices[i+1:]), (-1)**i)] for i in vertices]


def eliminate(column, pivots, q):
    for i, pivot in pivots.items():
        if i in column:
            a = column[i]
            for j, v in pivot.items():
                w = (column.get(j, 0) - a * v) % q
                if w:
                    column[j] = w
                else:
                    column.pop(j, None)


def image_exponent(columns, p, m):
    """Log base p of image size over Z/p^m, using sparse column elimination."""
    result = 0
    while m:
        q = p**m
        pivots = {}
        rest = []
        for col in columns:
            eliminate(col, pivots, q)
            i = next((i for i, v in col.items() if v % p), None)
            if i is None:
                if col:
                    rest.append({j: v // p for j, v in col.items()})
            else:
                inverse = pow(col[i], -1, q)
                pivots[i] = {j: (v * inverse) % q for j, v in col.items()}
        # A later unit pivot can affect an earlier column divisible by p.
        for col in rest:
            eliminate(col, pivots, q // p)
        result += m * len(pivots)
        columns = rest
        m -= 1
    return result


def check_elimination():
    rng = Random(20261220)
    for p, m in ((3, 2), (5, 1), (3, 3), (2, 3)):
        q = p**m
        for r in range(20):
            matrix = [[rng.randrange(q) for _ in range(3)] for _ in range(3)]
            if r % 2:
                matrix[0] = [a * p % q for a in matrix[0]]
            if r % 4:
                matrix[-1] = [a * p % q for a in matrix[1]]
            cols = [dict(enumerate(col)) for col in zip(*matrix)]
            actual = p**image_exponent(cols, p, m)
            points = {tuple(sum(a*x for a, x in zip(row, b)) % q for row in matrix)
                      for b in product(range(q), repeat=3)}
            assert actual == len(points), (p, m, matrix, actual, len(points))
    print("80 small image sizes matched full enumeration")


def jet_size(matrix, degree, p, m, start=0):
    """Return log image and log kernel size using inputs of degrees start to degree."""
    indices = [(i, d - i) for d in range(degree + 1) for i in range(d + 1)]
    index = {a: i for i, a in enumerate(indices)}
    cols = []
    for col in zip(*matrix):
        for x, y in indices:
            if x + y < start:
                continue
            cols.append({n * len(index) + index[u + x, v + y]: c % (p**m)
                         for n, entry in enumerate(col) for (u, v), c in entry.items()
                         if u + v + x + y <= degree and c % (p**m)})
    image = image_exponent(cols, p, m)
    return image, m * len(cols) - image


def check_kernels():
    checks = 0
    x, y = {(1, 0): 1}, {(0, 1): 1}
    x2, y2, xy = multiply(x, x), multiply(y, y), multiply(x, y)
    for p in (3, 5, 7):
        a, b = {(0, 0): p}, {(0, 0): p**2}
        examples = [
            (3, {(1, 2): add(a, xy), (1, 3): x, (2, 3): y}),
            (3, {(1, 2): add(a, xy), (1, 3): x2, (2, 3): y2}),
            (5, {(1, 2): a, (3, 4): add(b, xy), (1, 5): x, (2, 5): y,
                 (1, 3): y2, (2, 4): x2}),
            (5, {(1, 2): a, (4, 5): b, (1, 4): x, (2, 5): x, (2, 4): y, (3, 5): y}),
            (2, {(1, 2): add(a, x2)}),
            (4, {(1, 2): b, (3, 4): a, (1, 3): x, (2, 4): y}),
        ]
        for n, upper in examples:
            rows = range(1, n + 1)
            matrix = [[upper.get((i, j), add({}, upper.get((j, i), {}), -1))
                       for j in rows] for i in rows]
            vector = signed_pfaffians(matrix) if n % 2 else None
            if vector:
                for row in matrix:
                    total = {}
                    for aij, (wj,) in zip(row, vector):
                        total = add(total, multiply(aij, wj))
                    assert not total
            for m, k in product(range(1, 4), range(3)):
                degree = k + 2*m
                _, full = jet_size(matrix, degree, p, m)
                _, high = jet_size(matrix, degree, p, m, start=k + 1)
                target = jet_size(vector, k, p, m)[0] if vector else 0
                assert full - high == target, (p, n, m, k, full - high, target)
                checks += 1
    print(f"{checks} finite kernel projections passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization so the assertions run.")
    check_matchings()
    check_elimination()
    check_kernels()
