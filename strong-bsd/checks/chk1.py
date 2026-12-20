# Independent check of W(T) = log c - r log(kappa T) + 2a/T - 2 int_T^inf D/t^3 + Delta(T)
import math, sys
import numpy as np
def primes_upto(n):
    s = np.ones(n+1, dtype=bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
def ap_list(a1,a2,a3,a4,a6,P):
    # count affine points of y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6 mod p (p odd): disc in y = (a1 x + a3)^2 + 4 f(x)
    out = {}
    for p in P:
        p = int(p)
        if p == 2:
            cnt = 0
            for x in range(2):
                for y in range(2):
                    if (y*y + a1*x*y + a3*y - (x**3 + a2*x*x + a4*x + a6)) % 2 == 0: cnt += 1
            out[p] = p - cnt  # a_p = p + 1 - (cnt + 1)
            continue
        x = np.arange(p, dtype=np.int64)
        f = (((x + a2) % p) * x % p + a4) % p * x % p
        f = (f + a6) % p
        d = ((a1*x + a3) % p)**2 % p
        d = (d + 4*f) % p
        # legendre via table of squares
        sq = np.zeros(p, dtype=np.int8)
        sq[(x*x) % p] = 1
        chi = 2*sq[d].astype(np.int64) - 1
        chi[d == 0] = 0
        out[p] = -int(chi.sum())
    return out
def run(name, coeffs, N, r, c, Ts):
    Tmax = max(Ts)
    P = primes_upto(int(math.exp(Tmax))+1)
    ap = ap_list(*coeffs, P)
    g = 0.5772156649015329
    a = math.log(2*math.pi/math.sqrt(N)) + g
    kappa = math.exp(g - 1.5)
    # list of (y=j log p, A(p^j)/(j p^j))
    terms = []
    for p in P:
        p = int(p); lp = math.log(p); t = ap[p]
        if N % p == 0:
            j = 1
            while j*lp <= Tmax:
                terms.append((j*lp, t**j/(j*p**j))); j += 1
        else:
            # A(p^j) = alpha^j + beta^j via recurrence s_j = t s_{j-1} - p s_{j-2}
            s0, s1 = 2, t
            j = 1
            while j*lp <= Tmax:
                terms.append((j*lp, s1/(j*p**j)))
                s0, s1 = s1, t*s1 - p*s0
                j += 1
    ys = np.array([u for u,_ in terms]); ws = np.array([v for _,v in terms])
    for T in Ts:
        m = ys < T
        W = float((ws[m]*(1-ys[m]/T)**2).sum())
        # 2 int_T^inf D(t) dt/t^3, D = sum_m (1-e^{-mt})/m^2 ; approx zeta(2)/T^2 - tiny
        Dint = (math.pi**2/6)/T**2  # exp corrections < e^{-T}/T^2
        Q = W - 2*a/T + Dint
        print(name, "T=%g"%T, "W=%.9f"%W, "Q + r log(kappa T) - log c = %.9f" % (Q + r*math.log(kappa*T) - math.log(c)))
run("37a1", (0,0,1,-1,0), 37, 1, 0.3059997738340523, [6,8,10])
run("389a1", (0,1,1,-2,0), 389, 2, 0.759316500288, [4,6,8,10])
