"""Exact integer test for a nonreal zero of the tie scalar at p=3, n_p=7.

Run with python3 -B incidence-zero-check.py. Uses only Python integers.
The proof and the analytic estimate are in incidence-zero.md.
"""

N = 70
D = 336 * 768**4
ZERO = (0, 0, 0, 0)


def weak_diagonal():
    # G[i,j,k] = 3^(i+j) 768^k times the four entries at the zero-mean tie.
    # Store the triangular half. Rows beyond 2N are used only at i=j.
    G = {}
    pow3 = [3**i for i in range(2 * N + 2)]
    pow768 = [768**i for i in range(4 * N + 2)]

    def get(i, j, k):
        if min(i, j, k) < 0:
            return ZERO
        if i < j:
            f, a, b, c = G[j, i][k]
            return f, b, a, c
        return G[i, j][k]

    W = []
    for i in range(N + 1):
        for j in range(i + 1):
            row = G[i, j] = []
            top = max(2 * N, 4 * i + 1) if i == j else 2 * N
            for k in range(top + 1):
                if k > i + j:
                    h = 2 * (i + j) - k
                    r = tuple(256 * a for a in row[k - 1])
                    if h >= -1:
                        b, c = get(i, j, h), row[h + 1]
                        # 768 u v^t = (21,16,16,16)^t (16,3,3,37).
                        L = sum(m * (z - 768 * y) for m, y, z in
                                zip((16, 3, 3, 37), b, c))
                        power = pow768[k - h - 2]
                        r = tuple(x + power * (768**2 * y - 256 * z + m * L)
                                  for x, y, z, m in zip(r, b, c, (21, 16, 16, 16)))
                elif 2 * i > k:
                    b, c = get(k - i, j, k), get(k - i - 1, j, k)
                    a = get(i - 1, j, k)
                    s = pow3[2 * i - k]
                    r = (a[0] + s * (b[0] - c[0]), 3 * s * c[1],
                         a[2] + s * (b[2] - c[2]), 3 * s * c[3])
                else:
                    assert i == j and k == 2 * i
                    a = get(i - 1, j, k)
                    r = (int(i == 0), 3 * a[1], 3 * a[1], 3 * a[3])
                row.append(r)
        tail = G[i, i][4 * i + 1][0]
        assert i or tail == 336
        W.append(1 if i == 0 else 336**(i - 1) * tail)
        del G[i, i][2 * N + 1:]
    return W


def prescribed_diagonal():
    # V[i,j] = 3^(i+j) times the prescribed weak residue coefficient.
    V = [[0] * (N + 1) for _ in range(N + 1)]
    V[0][0] = 1
    for k in range(N):
        for h in (0, 1):
            for a, b, sign in ((k, k + 1, 1), (k + 1, k, 1), (k + 1, k + 1, -1)):
                weight = sign * 3**(a + b - h)
                for i in range(a, N + 1):
                    for j in range(b, N + 1):
                        V[i][j] += weight * V[i - a][j - b]
    return [(D // 9)**i * V[i][i] for i in range(N + 1)]


def main():
    W = weak_diagonal()
    C = prescribed_diagonal()
    assert C[0] == W[0] == 1
    # C[i] = D^i [q^i] c(q), L[i] = D^i i [q^i] log c(q).
    L = [0]
    for i in range(1, N + 1):
        C[i] -= sum(W[j] * C[i - j] for j in range(1, i + 1))
        L.append(i * C[i] - sum(L[j] * C[i - j] for j in range(1, i)))
    assert 144 * C[1] == -299 * D
    assert 1296 * C[2] == 1423 * D**2
    assert 11664 * C[3] == -4769 * D**3
    for i, expected in ((58, 562), (68, 2439), (70, 3496)):
        lower = 9**i * L[i] // (2 * i * (10 * D)**i)
        assert lower == expected
        print("degree", i, "floor of (9/10)^i [q^i] log c(q) / 2", lower)
    assert 9**N * L[N] > 2 * N * 3000 * (10 * D)**N


if __name__ == "__main__":
    main()
