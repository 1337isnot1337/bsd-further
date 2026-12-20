"""Finite coefficient check for incidence-verification.md.

Use the unramified forms (v0*w0)^2+(v0*w1)^2+(v1*w0)^2+4*(v1*w1)^2.
For p > 3 congruent to 3 mod 4 both discriminants have four distinct
geometric roots and no rational roots. All calculations are rational.
Run with python3 -B incidence-check.py. No input files are needed.
"""
from fractions import Fraction as Q
from math import isqrt


def trace(p):
    assert p > 3 and p % 4 == 3
    assert all(p % k for k in range(2, isqrt(p) + 1))
    # No points over v=infinity. For finite v count 1 + the quadratic character.
    squares = {k * k % p for k in range(1, (p + 1) // 2)}
    n = 2 * sum(-(v * v + 1) * (v * v + 4) % p in squares for v in range(p))
    return p + 1 - n


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def scale(t, vector):
    return tuple(t * x for x in vector)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def edge(x):
    # Residue values in the basis 1, R_v, R_w, K_1 from incidence-toric (3).
    a, b, c, d, _ = x
    return a + 2 * (b + c) + d


def series_product(x, y):
    return [sum(x[j] * y[k - j] for j in range(k + 1)) for k in range(len(x))]


def series_quotient(x, y):
    z = []
    for k in range(len(x)):
        z.append((x[k] - sum(z[j] * y[k - j] for j in range(k))) / y[0])
    return z


def check(p, N=6):
    a = trace(p)
    z = Q(1, p)
    mu = Q(p + 1 - a, p + 1)
    inv = Q(1, p + 1)
    H = {}
    zero = (Q(0),) * 5

    def h(i, j, k):
        return H.get((i, j, k), zero)

    def mean(x, second=False):
        u, b, c, d, _ = x
        if second:
            return u + c * mu, b + inv * d, 0, 0, 0
        return u + b * mu, 0, c + inv * d, 0, 0

    def fourier(i, j, k, second=False):
        def get(l):
            return h(i, l, k) if second else h(l, j, k)
        l = j if second else i
        pos = get(k - l - 1)
        avg = add(get(k - l), scale(z, sub(get(l - 1), pos)))
        return add(sub(pos, mean(pos, second)), mean(avg, second))

    def divisor(i, j, k):
        # Clear 1-z*C in the 2 by 2 edge matrix in incidence-toric (2).
        l = 2 * i + 2 * j - k
        b, c, prev = h(i, j, l + 1), h(i, j, l), h(i, j, k - 1)
        e = z * edge(prev) + (1 - z) * edge(b) + z * (b[4] - c[4])
        g = z * prev[4] + edge(b) - edge(c) + (1 - z) * c[4]
        return c[0], c[1], c[2], e - c[0] - 2 * (c[1] + c[2]), g

    for k in range(4 * N + 2):
        for i in range(N + 1):
            for j in range(N + 1):
                if k > i + j:
                    x = divisor(i, j, k)
                elif 2 * i > k:
                    x = fourier(i, j, k)
                elif 2 * j > k:
                    x = fourier(i, j, k, True)
                elif k == 0:
                    x = (Q(1), 0, 0, 0, 0)
                else:
                    # Positive tie. Recover all nonconstant parts with zero mean.
                    b, c = h(i - 1, j, k), h(i, j - 1, k)
                    x = add(sub(b, mean(b)), mean(sub(c, mean(c, True))))
                H[i, j, k] = x

    for (i, j, k), x in H.items():
        assert x == divisor(i, j, k)
        for second, l in [(False, i), (True, j)]:
            if k - l <= N:
                assert x == fourier(i, j, k, second)
        if 2 * i == 2 * j == k:
            assert mean(mean(x), True)[0] == int(k == 0)

    # At C=z on the curve the tail coefficient is multiplied by z.
    # After k=2*i+2*j+1, the edge vector has ratio z at each step.
    def value(i, j):
        def term(k):
            x = h(i, j, k)
            return (edge(x) + z * x[4]) * z ** (k - i - j)
        m = 2 * i + 2 * j + 1
        return (1 - z) * (sum(term(k) for k in range(m)) + term(m) / (1 - z * z))

    # Expand the target (18) in alpha, beta up to bidegree (N,N).
    V = [[Q(0)] * (N + 1) for _ in range(N + 1)]
    V[0][0] = Q(1)
    for r in range(N + 1):
        for weight in (Q(1), z):
            for di, dj, sign in ((r, r + 1, 1), (r + 1, r, 1), (r + 1, r + 1, -1)):
                for i in range(di, N + 1):
                    for j in range(dj, N + 1):
                        V[i][j] += sign * weight * V[i - di][j - dj]
    c = series_quotient([V[i][i] for i in range(N + 1)], [value(i, i) for i in range(N + 1)])
    assert c[1] == (1 + z)**2 - z*z*a - z*(p + 1 - a) - 2 + z*mu*inv
    for i in range(N + 1):
        for j in range(N + 1):
            assert V[i][j] == sum(c[k] * value(i - k, j - k) for k in range(min(i, j) + 1))

    def factor(k, lin, quad=0):
        f = [Q(1)] + [Q(0)] * N
        f[k] = lin
        if 2 * k <= N:
            f[2 * k] = quad
        return f

    # Divide by the main product before and after the extra zeta factors.
    old = c
    for k in range(1, N + 1):
        old = series_product(old, factor(k, 1))
        old = series_product(old, factor(k, -z * a, z))
        old = series_quotient(old, factor(k, -1))
    new = old
    for k in range(1, N + 1):
        new = series_product(new, factor(k, -z))
    print(f"p={p}, a_p={a}, through q^{N}, all coefficient identities passed")
    print("p times residual before", [round(float(p * v), 6) for v in old[1:]])
    print("p times residual after ", [round(float(p * v), 6) for v in new[1:]])


if __name__ == "__main__":
    for prime in (7, 43, 10007, 100003, 1000003):
        check(prime)
