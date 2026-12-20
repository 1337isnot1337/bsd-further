# Independent check (no PARI): M_E via L4's rank-free statistic (U) and via the Riesz form of the brief,
# with own a_p (point counts), own canonical heights (exact rational doubling), own real period (AGM).
import math, sys
from fractions import Fraction as Fr
import numpy as np
from math import comb, factorial, log, exp, pi, sqrt
g = 0.5772156649015329
def primes_upto(n):
    s = np.ones(n+1, dtype=bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
def ap_list(c, P):
    a1,a2,a3,a4,a6 = c; out = {}
    for p in P:
        p = int(p)
        if p == 2:
            cnt = sum(1 for x in range(2) for y in range(2) if (y*y+a1*x*y+a3*y-(x**3+a2*x*x+a4*x+a6))%2==0)
            out[p] = p - cnt; continue
        x = np.arange(p, dtype=np.int64)
        f = ((((x + a2) % p) * x % p + a4) % p * x + a6) % p
        d = (((a1*x + a3) % p)**2 + 4*f) % p
        sq = np.zeros(p, dtype=np.int8); sq[(x*x) % p] = 1
        chi = 2*sq[d].astype(np.int64) - 1; chi[d == 0] = 0
        out[p] = -int(chi.sum())
    return out
# ---- group law over Q (affine, None = O)
def add(c, P, Q):
    a1,a2,a3,a4,a6 = c
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if y1 + y2 + a1*x2 + a3 == 0: return None
        lam = (3*x1*x1 + 2*a2*x1 + a4 - a1*y1) / (2*y1 + a1*x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam*x1
    x3 = lam*lam + a1*lam - a2 - x1 - x2
    y3 = -(lam + a1)*x3 - nu - a3
    return (x3, y3)
def hx(P):
    if P is None: return 0.0
    x = P[0]; a, b = abs(x.numerator), x.denominator
    m = max(a, b)
    return m.bit_length()*math.log(2) if m.bit_length() > 900 else math.log(m)
def H(c, P, n=9):
    Q = P
    for _ in range(n): Q = add(c, Q, Q)
    return hx(Q) / 4**n
def agm(a, b):
    for _ in range(60):
        a, b = (a+b)/2, math.sqrt(a*b)
    return a
def real_period(c):
    a1,a2,a3,a4,a6 = c
    b2 = a1*a1+4*a2; b4 = 2*a4+a1*a3; b6 = a3*a3+4*a6
    r = np.roots([4, b2, 2*b4, b6])
    rr = sorted([z.real for z in r if abs(z.imag) < 1e-9], reverse=True)
    if len(rr) == 3:
        e1,e2,e3 = rr
        return 2*pi/agm(sqrt(e1-e3), sqrt(e1-e2))   # two real components
    else:
        e1 = rr[0]; z = [w for w in r if abs(w.imag) > 1e-9][0]
        # one component: Omega = 2*pi/agm(2*sqrt(|e1-z|), sqrt(2*|e1-z| + 2*(e1 - Re z)))  (standard)
        A = abs(e1 - z); B = e1 - z.real
        return 2*pi/agm(2*sqrt(A), sqrt(2*A + 2*B))
def irwin_tail(m):
    # w_m(y) = P(Y_1+..+Y_m > y), Y_i uniform [1,2]
    def w(y):
        if y <= m: return 1.0
        if y >= 2*m: return 0.0
        s = Fr(0)
        yy = Fr(y).limit_denominator(10**12)
        for j in range(m+1):
            t = 2*m - yy - j
            if t > 0: s += (-1)**j * comb(m, j) * t**m
        return float(s / factorial(m))
    return w
def ell(m):
    Hm = sum(1/i for i in range(1, m+1))
    s = 0.0
    for j in range(m+1):
        if 2*m - j > 0:
            s += (-1)**j*comb(m,j)*(2*m-j)**m*(math.log(2*m-j)-Hm)
    return s/factorial(m)
def by_terms(c, N, Tmax):
    P = primes_upto(int(math.exp(Tmax))+1); ap = ap_list(c, P); out = []
    for p in P:
        p = int(p); lp = math.log(p); t = ap[p]
        if N % p == 0:
            j = 1
            while j*lp <= Tmax: out.append((j*lp, t**j/(j*p**j))); j += 1
        else:
            s0, s1 = 2, t; j = 1
            while j*lp <= Tmax:
                out.append((j*lp, s1/(j*p**j))); s0, s1 = s1, t*s1 - p*s0; j += 1
    return out
def theta(gram, d, tau):
    r = len(gram)
    if r == 0: return float(d)
    if r == 1:
        return d*sum(math.exp(-n*n*gram[0][0]/tau) for n in range(-400, 401))
    s = 0.0
    for i in range(-80, 81):
        for j in range(-80, 81):
            q = gram[0][0]*i*i + 2*gram[0][1]*i*j + gram[1][1]*j*j
            s += math.exp(-q/tau)
    return d*s
def run(name, c, N, gens, d, cprod, ms):
    Om = real_period(c)
    gens = [(Fr(x), Fr(y)) for x, y in gens]
    r = len(gens)
    gram = [[0.0]*r for _ in range(r)]
    for i in range(r):
        gram[i][i] = H(c, gens[i])
    for i in range(r):
        for j in range(i+1, r):
            hs = H(c, add(c, gens[i], gens[j]))
            gram[i][j] = gram[j][i] = (hs - gram[i][i] - gram[j][j])/2
    R = 1.0 if r == 0 else (gram[0][0] if r == 1 else gram[0][0]*gram[1][1]-gram[0][1]**2)
    b = Om*cprod
    print(name, "Omega=%.7f" % Om, "Reg=%.8f" % R, "gram=", [[round(v,6) for v in row] for row in gram])
    terms = by_terms(c, N, 2*max(ms))
    for m in ms:
        w = irwin_tail(m); Pm = sum(v*w(y) for y, v in terms if y < 2*m)
        tau = math.exp(g + ell(m))/pi
        val = math.exp(Pm)*theta(gram, d, tau)**2/b
        print("   m=%d tau_m=%.8f  exp(P_m) Theta^2 / b = %.6f" % (m, tau, val))
run("11a1", (0,-1,1,-10,-20), 11, [], 5, 5, [4,6])
run("37a1", (0,0,1,-1,0), 37, [(0,0)], 1, 1, [4,6])
run("389a1", (0,1,1,-2,0), 389, [(0,0),(-1,1)], 1, 1, [4,6])
