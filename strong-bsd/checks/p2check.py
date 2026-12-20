# Sanity check of  P_2(Lam) = r(3/2 - gamma - log Lam) + log c_r + o(1)
import numpy as np, math, sys
X = int(sys.argv[1]) if len(sys.argv) > 1 else 150000
sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(X**0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
def ap_list(b2, b4, b6, a_inv):
    out = {}
    a1, a2, a3, a4, a6 = a_inv
    for p in primes:
        p = int(p)
        if p == 2:
            cnt = 1
            for x in range(2):
                for y in range(2):
                    if (y*y + a1*x*y + a3*y - (x**3 + a2*x*x + a4*x + a6)) % 2 == 0: cnt += 1
            out[p] = p + 1 - cnt; continue
        x = np.arange(p, dtype=np.int64)
        chi = -np.ones(p, dtype=np.int64); chi[(x*x) % p] = 1; chi[0] = 0
        f = ((((4*x + b2) % p) * x + 2*b4) % p * x + b6) % p
        out[p] = -int(chi[f].sum())
    return out
G = 0.5772156649015329
def P2(ap, bad, Lam):
    s = 0.0
    for p, a in ap.items():
        lp = math.log(p)
        if lp >= Lam: break
        if p in bad:
            A_prev, j, pw = None, 1, a
            while j*lp < Lam:
                s += (a**j) * lp / (p**j * j*lp) * (1 - j*lp/Lam)**2; j += 1
        else:
            # power sums A_j = alpha^j + beta^j: A_0=2, A_1=a, A_j = a A_{j-1} - p A_{j-2}
            A0, A1, j = 2.0, float(a), 1
            while j*lp < Lam:
                s += A1 * lp / (p**j * j*lp) * (1 - j*lp/Lam)**2
                A0, A1 = A1, a*A1 - p*A0; j += 1
    return s
for name, inv, bad, r, cr in [("37a1", (0,0,1,-1,0), {37}, 1, 0.3059997738340523),
                              ("389a1", (0,1,1,-2,0), {389}, 2, 0.7593165002884268)]:
    a1,a2,a3,a4,a6 = inv
    b2, b4, b6 = a1*a1 + 4*a2, 2*a4 + a1*a3, a3*a3 + 4*a6
    ap = ap_list(b2, b4, b6, inv)
    print(name, "a_p:", [ap[p] for p in (2,3,5,7,11,13)])
    for Lam in (8.0, 10.0, math.log(X)):
        val = P2(ap, bad, Lam)
        pred = r*(1.5 - G - math.log(Lam)) + math.log(cr)
        print(f"  Lam={Lam:.3f}  P2={val:+.5f}  predicted={pred:+.5f}  diff={val-pred:+.5f}  exp-> c_r est={math.exp(val - r*(1.5-G-math.log(Lam))):.5f} (true {cr:.5f})")
