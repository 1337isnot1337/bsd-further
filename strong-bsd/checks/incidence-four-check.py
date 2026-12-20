"""Check (5) and (7) of incidence-four.md at two ramified models.

Run with Python 3 and NumPy. The finite grids use arithmetic modulo 1000003.
The braid check uses exact rational interpolation.
"""
from fractions import Fraction
from itertools import product
import numpy as np


def braid():
    # After clearing the four linear denominators, the degrees in
    # lambda, A, C are at most 4, 3, 4. The last term loses (1+lambda)^2.
    for p, m, n in product((3, 5, 7, 11, 13), range(1, 5), range(1, 6)):
        z, A, C = Fraction(1, p), Fraction(m, 5), Fraction(n, 6)
        nu = 2 * z / (1 + z)**2
        i, j, k, l = [(1 + z) * (x - 1) / (1 - z*x) for x in (A, A*C, A*C*C, C)]
        assert i*j + i*l + k*l - j*k + i*j*l + i*k*l + nu*i*j*k*l == 0
    print("Braid numerator vanishes on the full 5 by 4 by 5 interpolation grid.")


mod = 1000003
p = 3
limit = 4
z = pow(p, -1, mod)
gamma = pow(1 + z, -1, mod)


def size(r):
    return 1 if r == 0 else (p + 1) * p**(r - 1)


def check(form):
    # Contiguous blocks are projective residue cells at every lesser depth.
    pairs = [(0, 1), (1, 1), (2, 1), (1, 0)]
    for r in range(1, limit):
        pairs = [(x + b*h*p**r, y + (1-b)*h*p**r)
                 for x, y in pairs for h in range(p) for b in [int(y == 1)]]
    x, y = np.array(pairs, dtype=np.int64).T
    vals = form(x[:, None], y[:, None], x[None, :], y[None, :])
    d = sum((vals % p**r == 0).astype(np.int64) for r in range(1, limit + 1))
    edge = (d[::p**(limit-1), ::p**(limit-1)] > 0)
    n = int(edge.sum())
    omega = z * n * gamma**2 % mod
    kappa = (omega - 2 * gamma) % mod
    u = np.array([omega, 1, 1, 1])
    v = np.array([z, -z*kappa, -z*kappa, 1+z+z*(2*kappa-omega)]) % mod

    def avg(f, r, second=False):
        if r < 0:
            return 0
        if second:
            return avg(f.T, r).T
        width = size(limit) // size(r)
        g = f.reshape(size(r), width, -1).sum(axis=1)
        return np.repeat(g * pow(width, -1, mod) % mod, width, axis=0)

    def delta(f, r, second=False):
        return (avg(f, r, second) - avg(f, r - 1, second)) % mod

    def poly(r, s):
        if r == s:
            return [0]
        if s == 0:
            return [1] if r == 1 else [gamma] + [gamma*(1-z) % mod]*(r-2) + [gamma]
        return [gamma] + [gamma*(1-z) % mod]*(r-s-1) + [-gamma*z % mod]

    J = {}
    for r, s in product(range(limit+1), repeat=2):
        m = max(r, s)
        if m:
            J[r, s] = delta(delta(np.int64(d >= m)*p**m, r), s, True)

    rows, H = {}, {}
    zero = np.zeros(4, dtype=np.int64)
    blank = np.zeros_like(d)

    def row(i, j, k):
        return rows.get((i, j, k), zero)

    def get(i, j, k):
        return H.get((i, j, k), blank)

    def end(i, j, k, second=False):
        def at(a):
            return row(i, a, k) if second else row(a, j, k)
        a = j if second else i
        pos = at(k - a - 1)
        mean = at(k - a) + z * (at(a - 1) - pos)
        return np.where([True, second, not second, False], mean, pos)

    for k, i, j in product(range(limit+1), repeat=3):
        if k > i+j:
            l = 2*i + 2*j - k
            a, b = row(i, j, l), row(i, j, l+1)
            h = a + z*(row(i, j, k-1)-b) + u*(int(v @ (b-a)) % mod)
        elif 2*i > k:
            h = end(i, j, k)
        elif 2*j > k:
            h = end(i, j, k, True)
        else:
            a, b = row(i-1, j, k), row(i, j-1, k)
            h = np.array([int(k == 0), a[1], b[2], a[3]])
        rows[i, j, k] = h % mod

        # Build full angular coefficients from the four entries.
        g = np.full_like(d, int(h[0]) % mod)
        for (r, s), basis in J.items():
            m = max(r, s)
            if m > k:
                continue
            l = k-m+1
            coeff = int(row(i, j, l)[3])
            for a, weight in enumerate(poly(m, min(r, s))):
                b = row(i, j-a, l) if r > s else row(i-a, j, l)
                coeff += weight * int(b[1 if r > s else 2] - b[3])
            g = (g + (coeff * pow(z, m-1, mod) % mod) * basis) % mod
        H[i, j, k] = g

    # Check the original angular equations directly on all direction pairs.
    for (i, j, k), g in H.items():
        for second, a in ((False, i), (True, j)):
            def at(l):
                return get(i, l, k) if second else get(l, j, k)
            left = g - at(k-a) - z*(at(a-1)-at(k-a-1))
            assert not avg(left % mod, 0, second).any()
            for r in range(1, limit+1):
                assert not delta(g-at(k-r-a), r, second).any()
        for n0 in range(max(0, 2*k - 2*i - 2*j)):
            mask = d == min(limit, n0)
            assert np.array_equal(g[mask], get(i, j, 2*i+2*j+n0-k)[mask])
        if 2*i == 2*j == k:
            assert int(g.sum()) % mod == int(k == 0) * g.size % mod
    branches = [int((edge.sum(axis=ax) == 1).sum()) for ax in (0, 1)]
    print(f"p={p}, n_p={n}, branches={branches}, {len(H)} coefficients on "
          f"{d.size} pairs each, all Fourier, tie and divisor checks passed.")


if __name__ == "__main__":
    braid()
    check(lambda x, y, t, u: x*x*(t*t+u*u)+y*y*(t*t+2*u*u))
    check(lambda x, y, t, u: x*x*u*u-x*y*t*t-y*y*(t*u+u*u))
