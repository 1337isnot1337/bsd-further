# Check of Proposition 6.1 (heights-lattice.md) on 389a1 and 5077a1, floating point only.
# Independent prime sums (brute-force a_p); lattice and zero data read from L4's curves.json.
import json, math, sys
from itertools import product
J = json.load(open('../numerics/curves.json'))
EG = 0.5772156649015329
def ap_list(ainv, N, X):
    a1,a2,a3,a4,a6 = ainv
    sieve = bytearray([1])*(X+1); sieve[0:2]=b'\0\0'
    for i in range(2,int(X**.5)+1):
        if sieve[i]: sieve[i*i::i]=bytearray(len(sieve[i*i::i]))
    out = {}
    for p in range(2,X+1):
        if not sieve[p]: continue
        # count affine points of y^2+a1xy+a3y = x^3+a2x^2+a4x+a6 over F_p
        cnt = 0
        if p == 2:
            for x in range(2):
                for y in range(2):
                    if (y*y+a1*x*y+a3*y - (x**3+a2*x*x+a4*x+a6)) % 2 == 0: cnt += 1
        else:
            sq = [0]*p
            for y in range(p): sq[y*y % p] += 1
            for x in range(p):
                # (2y+a1x+a3)^2 = 4x^3+b2x^2+2b4x+b6
                rhs = (4*x**3 + (a1*a1+4*a2)*x*x + 2*(2*a4+a1*a3)*x + (a3*a3+4*a6)) % p
                cnt += sq[rhs]
        out[p] = p - cnt   # a_p = p+1-#E(F_p), #E = cnt+1 ; for bad p this is the usual a_p in {0,1,-1}
    return out
def P2(ainv, N, T):
    X = int(math.exp(T))
    ap = ap_list(ainv, N, X)
    s = 0.0
    for p,a in ap.items():
        lp = math.log(p)
        if N % p == 0:
            A_prev, A = None, None
            j = 1
            while j*lp < T:
                Aj = a**j
                s += Aj/(j*p**j)*(1-j*lp/T)**2
                j += 1
        else:
            # A(p^j) = alpha^j+beta^j: A0=2, A1=a, A_{j+1} = a A_j - p A_{j-1}
            A0, A1 = 2, a
            j = 1
            while j*lp < T:
                s += A1/(j*p**j)*(1-j*lp/T)**2
                A0, A1 = A1, a*A1 - p*A0
                j += 1
    return s
def ED(T, n=20000):
    # 2 * int_T^inf D(t) dt/t^3, D(t) = sum_{m>=1} (1-e^{-mt})/m^2 ; closed form per m
    # int_T^inf (1-e^{-mt}) t^-3 dt = 1/(2T^2) - int_T^inf e^{-mt} t^-3 dt ; do numerically by substitution t = T/u
    tot = 0.0
    for m in range(1, 400):
        # int_T^inf e^{-mt} t^{-3} dt, Simpson in u in (0,1], t = T/u, dt/t^3 = u du / T^2
        N_ = 2000; h = 1.0/N_; acc = 0.0
        for k in range(N_+1):
            u = k*h
            f = 0.0 if u == 0 else u*math.exp(-m*T/u)
            acc += f*(1 if k in (0,N_) else (4 if k%2 else 2))
        I = acc*h/3/T**2
        tot += (1/(2*T*T) - I)/m**2
        if m*T > 60:
            # remaining terms: sum 1/(2 T^2 m^2)
            tot += (math.pi**2/6 - sum(1/k**2 for k in range(1,m+1)))/(2*T*T)
            break
    return 2*tot
def theta(gram, d, tau):
    r = len(gram)
    # enumerate lattice vectors with <v,v> <= 40*tau
    import numpy as np
    G = np.array(gram); Ginv = np.linalg.inv(G)
    bound = [int(math.sqrt(40*tau*Ginv[i][i]))+1 for i in range(r)]
    s = 0.0
    for v in product(*[range(-b,b+1) for b in bound]):
        v = np.array(v); s += math.exp(-float(v@G@v)/tau)
    return d*s, float(np.linalg.det(G))
def Delta(zeros_all_sum_inv2, zeros, T):
    # Delta(T) = sum_u (2/(u^2 T^2)) k(uT), k(x) = 1 - 2 int_1^inf cos(xs) s^-3 ds ; tail zeros: k ~ 1
    def k(x):
        N_=20000; acc=0.0; h=1.0/N_
        for i in range(N_+1):
            w = i*h   # s = 1/w, ds/s^3 = w dw
            f = 0.0 if w==0 else w*math.cos(x/w)
            acc += f*(1 if i in (0,N_) else (4 if i%2 else 2))
        return 1-2*acc*h/3
    s = 0.0; used = 0.0
    for u in zeros:
        if u <= 0: continue
        x = u*T
        s += 2/(x*x)*(k(x) if x < 400 else 1.0); used += 1/u**2
    s += 2/(T*T)*max(0.0, zeros_all_sum_inv2 - used)
    return s
for name, ainv in (('389a1',[0,1,1,-2,0]), ('5077a1',[0,0,1,-7,6])):
    c = J[name]; N, r, d = c['N'], c['r'], c['d']
    a = math.log(2*math.pi/math.sqrt(N)) + EG
    kappa = math.exp(EG-1.5)
    M = c['c']*d*d/(c['omega']*c['R']*c['cp'])
    for T,tau in ((6,2.0),(8,2.0),(8,6.0),(9,10.0)):
        p2 = P2(ainv, N, T)
        th, det = theta(c['gram'], d, tau)
        logA = math.log(1/(c['omega']*c['cp'])) + r*math.log(kappa*T/(math.pi*tau)) + 2*math.log(th) + p2 - 2*a/T + ED(T)
        defect = logA - math.log(M)
        thstar = th*math.sqrt(det)/(d*(math.pi*tau)**(r/2))
        dz = Delta(c['sum_u_inv2'], c['zeros'], T)
        print(f"{name} T={T} tau={tau}: logA-logM={defect:.8f}  2log(theta*)={2*math.log(thstar):.8f}  Delta(T) from zeros={dz:.8f}  sum={2*math.log(thstar)+dz:.8f}  M={M:.9f}")
