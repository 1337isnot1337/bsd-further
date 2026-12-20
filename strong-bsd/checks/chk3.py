# L5 round-two checks (light, pure Python)
import math
# (a) half-step.md (8): K_p/H_p = (q,l^2 q;q^2)/(q^2,l^2 q^2;q^2) * prod P(q^{j+1/2})/P(q^{j+1}),
#     claimed ~ sqrt(2 tau/pi) * sqrt((1-p^-2) * n_p/p)  (reflection-boundary.md (1)), q=e^{-tau}
def ratio8(p, ap, tau):
    lam = 1.0/p; eta = lam**0.5; a = ap/p**0.5
    q = math.exp(-tau)
    P = lambda v: 1 - eta*a*v + lam*v*v
    s = 0.0
    j = 0
    while True:
        q2j = math.exp(-2*tau*j)
        t1 = math.log1p(-q*q2j) - math.log1p(-q*q*q2j)
        t2 = math.log1p(-lam*lam*q*q2j) - math.log1p(-lam*lam*q*q*q2j)
        t3 = math.log(P(math.exp(-tau*(j+0.5)))) - math.log(P(math.exp(-tau*(j+1))))
        s += t1 + t2 + t3
        if tau*j > 45: break
        j += 1
    return math.exp(s)
print("(a) local half-step ratio vs sqrt(2tau/pi)*sqrt((1-p^-2) n_p/p)")
for p, ap in []:
    for tau in [0.05, 0.01, 0.002]:
        lhs = ratio8(p, ap, tau)
        rhs = math.sqrt(2*tau/math.pi)*math.sqrt((1-p**-2)*(p+1-ap)/p)
        print("  p=%2d a_p=%2d tau=%.3f  ratio=%.8f  predicted=%.8f  quotient=%.6f" % (p, ap, tau, lhs, rhs, lhs/rhs))
# (b) removed-factor identity: prod_{j>=1} [((2jh)^2+1)/((2jh)^2-1)] / [(((2j-1)h)^2+1)/(((2j-1)h)^2-1)] = tanh(pi/2h) cot(pi/2h)
print("(b) tanh*cot identity")
for h in [0.37, 0.211, 0.083]:
    s = 0.0
    for j in range(1, 400000):
        e = (2*j*h)**2; o = ((2*j-1)*h)**2
        s += math.log(abs((e+1)/(e-1))) - math.log(abs((o+1)/(o-1)))
    sign = 1
    # sign: count odd terms with (o-1)<0 and even terms with (e-1)<0
    ne = sum(1 for j in range(1, 100000) if (2*j*h)**2 < 1); no = sum(1 for j in range(1, 100000) if ((2*j-1)*h)**2 < 1)
    sign = (-1)**(ne+no)
    x = math.pi/(2*h)
    print("  h=%.3f  product=%.6f  tanh*cot=%.6f" % (h, sign*math.exp(s), math.tanh(x)/math.tan(x)))
# (c) omitted because its proposed normalization was invalid.
# (d) saturated.md (1): allocation variance sum_{p<=X}(e_p log p)^2 ~ X log X
def primes(n):
    s = bytearray([1])*(n+1); s[0:2] = b'\x00\x00'
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
print("(d) sum (e_p log p)^2 / (X log X)")
for X in [10**4, 10**5, 10**6, 10**7]:
    t = math.log(X); S = 0.0
    for p in primes(X):
        lp = math.log(p); e = int(t/lp + 1e-12); S += (e*lp)**2
    print("  X=%d ratio=%.5f  (1-1/t=%.5f)" % (X, S/(X*t), 1-1/t))
# (e) order-ideals.md / ideal-mean.md (8), m=2 split order R={(a,b):a=b mod p^k}: (1-T)^2 * sum N_n T^n at T=1 should be p^k
print("(e) split quadratic order: ideals by index, correction polynomial at T=1 vs p^k")
def count_ideals(p, k, nmax):
    # R has Z_p-basis u=(1,1), v=(p^k,0); v*u=v, v*v=p^k v. Sublattices of Z^2 (coords in u,v) of index p^n in HNF:
    # generators g1=(a,b), g2=(0,dd), a*dd=p^n, 0<=b<dd. Ideal iff V(g1),V(g2) in L, V(x,y)=(0, x+p^k y).
    res = []
    for n in range(nmax+1):
        cnt = 0
        for i in range(n+1):
            a = p**i; dd = p**(n-i)
            for b in range(dd):
                # membership of (0,z) in L: need (0,z) = s*(a,b)+t*(0,dd) => s=0 => dd | z
                z1 = a + p**k*b      # V(g1) = (0, a + p^k b)
                z2 = p**k*dd         # V(g2)
                if z1 % dd == 0 and z2 % dd == 0: cnt += 1
        res.append(cnt)
    return res
for p, k in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
    nmax = 2*k+6
    N = count_ideals(p, k, nmax)
    # multiply by (1-T)^2
    c = [N[n] - 2*(N[n-1] if n>=1 else 0) + (N[n-2] if n>=2 else 0) for n in range(nmax+1)]
    print("  p=%d k=%d  N_n=%s  (1-T)^2*series=%s  value at T=1: %d  p^k=%d" % (p, k, N[:6], c, sum(c), p**k))
