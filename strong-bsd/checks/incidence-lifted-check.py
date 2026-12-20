"""Exact Laurent coefficient check for incidence-lifted-form.md.

Rows use unnormalized bases. All coefficients in this calculation are
rational because t=p/d^2 makes sqrt(lambda*t)=1/d.
"""
from fractions import Fraction as Q


def scalar(a, v):
    return {k: a*x for k, x in v.items() if a*x}


def add(*vs):
    d = {}
    for v in vs:
        for k, x in v.items():
            d[k] = d.get(k, 0) + x
    return {k: x for k, x in d.items() if x}


def mul(v, w):
    return add(*({j+k: x*y for j, y in w.items()} for k, x in v.items()))


def row_times(v, M):
    return add(*(scalar(x, M[k]) for k, x in v.items()))


def test(p, count, d, N=6, gaps=4):
    l, t, a = Q(1, p), Q(p, d*d), Q(1, d)
    g, q, theta = 1/(1+l), t*t, a*a
    assert theta == l*t and 0 < t < 1
    F = lambda x: 1-l*(p+1-count)*x+l*x*x
    size = N + gaps + 1
    x = [q**n for n in range(size+1)]
    b = [1-l*l*y*y for y in x]
    A, h, ht, m = [Q(1)], [Q(1)], [Q(1)], [Q(0)]
    for n in range(1, size+1):
        y = x[n]
        h.append(h[-1]*(1-l*x[n-1])/(1-y))
        ht.append(ht[-1]*(1-l*y)/(1-y))
        A.append(A[-1]*theta*(1-y)*b[n]*F(x[n-1]) /
                 ((1-l*l*x[n-1])*b[n-1]*F(l*y)))
        m.append(A[n]*(1-l)**2/((1-y)*(1-l*l*y)))

    def poly(H, n):
        return {n-2*j: H[j]*H[n-j] for j in range(n+1)}

    P = [poly(h, n) for n in range(size+1)]
    S = [{}] + [mul({-1: 1, 1: -l}, poly(ht, n-1)) for n in range(1, size+1)]
    J, Z, T, W = {}, {}, {}, {}
    for n in range(1, size):
        y = x[n]
        J[n] = {n+1: a*m[n]*(1-y)/b[n]}
        Z[n] = {n+1: a*(1-y)/(1-l*y)}
        if n > 1:
            J[n][n-1] = a*m[n]*l*y*(1-l*l*y)/b[n]
            Z[n][n-1] = a*(1-l*l*y)/(1-l*y)
        T[n], W[n] = {n: (1-y)/(1-l)}, {}
        for j in range(n):
            c = (1+l)*(1-l*x[j])/(1-l)
            if (n-j) % 2:
                W[n][j] = a*c*l**((n-j-1)//2)
            else:
                T[n][j] = c*l**((n-j-2)//2)

    checks = 0
    for n in range(1, N+1):
        y = x[n]
        beta = (t**(-n)+l*t**n)/(1+l)
        H = add({j: v/t**j for j, v in P[n].items()}, scalar(-beta, P[n]))
        assert H == scalar(-g*(1-l)/t**n, S[n])
        rows = [{n: m[n]}, J[n]]
        for k in range(2, gaps+1):
            rows.append(add(row_times(rows[-1], Z), scalar(-theta, rows[-2])))
        for k, row in enumerate(rows):
            df = mul({0: g, 2: -l*g}, {2*j: 1 for j in range(k)})
            for edge in (False, True):
                if edge:
                    degree_poly = add(df, {2*k: 1})
                    out = (add(row_times(row, T), scalar(-1, row_times(rows[k-1], W)))
                           if k else {n: A[n]*(1-l)/(1+l*y)})
                    actual = row_times(out, P)
                else:
                    degree_poly = df
                    actual = row_times(row, S)
                core = add(scalar(m[n], S[n]),
                           mul(degree_poly, add(scalar(-m[n], S[n]),
                                                scalar(A[n]*(1-l)/(1+l*y), P[n]))))
                expected = mul({-k: a**k}, core)
                assert actual == expected, (p, n, k, edge)
                checks += 1
    print("p", p, "point count", count, "t", t, "matched Laurent rows", checks)


if __name__ == "__main__":
    for args in ((3, 7, 2), (5, 2, 3), (101, 84, 11), (10007, 9900, 109)):
        test(*args)
