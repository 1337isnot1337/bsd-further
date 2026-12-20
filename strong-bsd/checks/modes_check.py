# Light checks for modes-audit.md (numpy only).
import numpy as np, math, itertools
# --- (A) Mellin tail ratio for 389a1: y^2+y=x^3+x^2-2x, r=2  (modes.md section 10 table)
a1,a2,a3,a4,a6 = 0,1,1,-2,0
N=389; alpha=math.sqrt(N)/(2*math.pi)
K=400
def ap(p):
    x=np.arange(p,dtype=np.int64); y=np.arange(p,dtype=np.int64)
    rhs=(x*x*x+a2*x*x+a4*x+a6)%p
    cnt=0
    lhs=(y*y+a3*y)%p   # y^2 + a1 x y + a3 y with a1=0
    hist=np.bincount(lhs,minlength=p)
    cnt=int(hist[rhs].sum())
    return p-cnt
primes=[p for p in range(2,K+1) if all(p%q for q in range(2,int(p**.5)+1))]
a=[0]*(K+1); a[1]=1
app={p:ap(p) for p in primes}
# prime powers then multiplicativity
for p in primes:
    pk=p; prev2=1; prev1=app[p]
    a[p]=app[p]
    while pk*p<=K:
        pk*=p
        chi = 0 if N%p==0 else 1
        cur=app[p]*prev1-chi*p*prev2
        a[pk]=cur; prev2,prev1=prev1,cur
for n in range(2,K+1):
    if a[n]==0 and n not in primes:
        # factor
        m=n; val=1; ok=True
        for p in primes:
            if p*p>m: break
            if m%p==0:
                pk=1
                while m%p==0: m//=p; pk*=p
                val*=a[pk]
        if m>1: val*=a[m]
        a[n]=val
print("a_p 389a1:",[app[p] for p in primes[:8]])
v=np.linspace(0,12,240001); dv=v[1]-v[0]
def tail_ratio(n,r=2):
    m=2*n+r
    lw=np.where(v>0,m*np.log(np.maximum(v,1e-300)),-np.inf)
    tot=[]
    base=None
    terms=[]
    for k in range(1,K+1):
        if a[k]==0: terms.append(0.0); continue
        f=np.exp(v-k*np.exp(v)/alpha+lw-m*math.log(3.0))
        terms.append(a[k]*np.trapezoid(f,dx=dv))
    return sum(terms[1:])/sum(terms)
for n in (8,16,32):
    print("n=%d tail/total = %.4e"%(n,tail_ratio(n)))
# --- (B) section 9 identity
def lhs(u,s,a_): return math.sqrt((u*u+s*s)/(u*u+a_*a_))-1
def rhs(u,s,a_,M=200000):
    t=(np.arange(M)+0.5)*(math.pi/2)/M
    d=s*s-a_*a_
    return (1/math.pi)*np.sum(2*d*np.cos(t)**2/(u*u+a_*a_+d*np.sin(t)**2))*(math.pi/2)/M
for (u,s,a_) in ((0.0,2.0,0.5),(3.3,1.0,0.1),(14.1,5.0,2.0)):
    print("sec9",u,s,a_,lhs(u,s,a_),rhs(u,s,a_))
