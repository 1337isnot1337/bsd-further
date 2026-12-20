"""Independent rational tests for the diagonal series in incidence-diagonal.md.

Run with plain Python 3. The scalar test compares exact Taylor coefficients
with the three-reflection recurrence, not sampled function values.
"""
from fractions import Fraction as Q


def recurrence(p, n, N):
    l = Q(1, p)
    w = l * n / (1 + l)**2
    kappa = w - 2 / (1 + l)
    U = (w, 1, 1, 1)
    v = (l, -l * kappa, -l * kappa, 1 + l + l * (2*kappa - w))
    Y = {}

    def get(i, j, k):
        return Y.get((i, j, k), (0, 0, 0, 0))

    for k in range(4*N + 2):
        for i in range(N + 1):
            for j in range(N + 1):
                if k > i + j:
                    h = 2*(i+j) - k
                    a, b, c = get(i, j, k-1), get(i, j, h), get(i, j, h+1)
                    s = sum(t*(z-y) for t, y, z in zip(v, b, c))
                    r = tuple(l*(x-z) + y + m*s for x, y, z, m in zip(a, b, c, U))
                elif 2*i > k:
                    a, b, c = get(i-1, j, k), get(k-i, j, k), get(k-i-1, j, k)
                    r = tuple(b[h]+l*(a[h]-c[h]) if h in (0, 2) else c[h]
                              for h in range(4))
                elif 2*j > k:
                    a, b, c = get(i, j-1, k), get(i, k-j, k), get(i, k-j-1, k)
                    r = tuple(b[h]+l*(a[h]-c[h]) if h in (0, 1) else c[h]
                              for h in range(4))
                else:
                    a, b = get(i-1, j, k), get(i, j-1, k)
                    r = (int(i == 0), a[1], b[2], a[3])
                Y[i, j, k] = r
    W = [Q(p**(2*i+1)) * Y[i, i, 4*i+1][0] / w for i in range(N+1)]
    V = [[Q(0)] * (N+1) for _ in range(N+1)]
    V[0][0] = Q(1)
    for k in range(N):
        for c in (Q(1), l):
            for a, b, sign in ((k, k+1, 1), (k+1, k, 1), (k+1, k+1, -1)):
                for i in range(a, N+1):
                    for j in range(b, N+1):
                        V[i][j] += sign*c*V[i-a][j-b]
    result = []
    for i in range(N+1):
        result.append(V[i][i]-sum(result[i-j]*W[j] for j in range(1, i+1)))
    return result


def diagonal(p, count, N):
    l, a = Q(1, p), p + 1 - count

    def add(*terms):
        return [sum(row) for row in zip(*terms)]

    def mono(d, c=1):
        return [Q(c if i == d else 0) for i in range(N+1)]

    one = mono(0)

    def mul(*factors):
        r = factors[0]
        for f in factors[1:]:
            r = [sum(r[i] * f[j-i] for i in range(j+1)) for j in range(N+1)]
        return r

    def inv(f):
        r = [1/f[0]]
        for j in range(1, N+1):
            r.append(-sum(r[i]*f[j-i] for i in range(j))/f[0])
        return r

    def binom(d, c=1):
        return add(one, mono(d, -c))

    def F(d, c=1):
        return add(one, mono(d, -l*a*c), mono(2*d, l*c*c))

    base = one
    for j in range(1, N+1):
        top = mul(binom(j, l*l), binom(j), F(j, l))
        bottom = mul(binom(j, l), binom(j, l), binom(j, -1), binom(j, -l), F(j))
        base = mul(base, top, inv(bottom))

    # h[j] = (lambda;q)_j/(q;q)_j, B[j] = 1/(q;q)_j.
    h, B, coef = [one], [one], [one]
    for j in range(1, 2*N+1):
        h.append(mul(h[-1], binom(j-1, l), inv(binom(j))))
        B.append(mul(B[-1], inv(binom(j))))
        top = mul(binom(j), binom(2*j, l*l), F(j-1))
        bottom = mul(binom(j-1, l*l), binom(2*j-2, l*l), F(j, l))
        coef.append(mul(coef[-1], top, inv(bottom)))

    # CT of z^(2e) times the reciprocal of the pure-root factors.
    J = {}
    for e in range(-N, N+1):
        J[e] = add(*(mul(mono(k + max(0, e), l**(2*k+abs(e))), B[k], B[k+abs(e)])
                     for k in range(N+1)))
    total = mono(0, 0)
    for m in range(N+1):
        L = add(*(mul(h[j], h[2*m-j], J[m-j]) for j in range(2*m+1)))
        total = add(total, mul(mono(m, l**(2*m)), coef[2*m], L, L))
    return mul(base, total)


def main():
    N = 8
    for p, count in ((3, 1), (3, 4), (3, 7), (5, 8), (7, 9), (13, 11)):
        via_reflections = recurrence(p, count, N)
        via_diagonal = diagonal(p, count, N)
        for j, (x, y) in enumerate(zip(via_reflections, via_diagonal)):
            assert x == y, (p, count, j, x, y)
        print("p", p, "point count", count, "matched through degree", N)


if __name__ == "__main__":
    main()
