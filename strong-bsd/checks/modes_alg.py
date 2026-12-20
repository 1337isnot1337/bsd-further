# Exact checks of the algebra in modes.md (4), Schur step, section 6, section 10.  Pure Python.
from fractions import Fraction as Fr
from itertools import combinations
import random, math
random.seed(7)
class Du:  # dual numbers a + b v, v^2 = 0
    __slots__=("a","b")
    def __init__(s,a,b=0): s.a=Fr(a); s.b=Fr(b)
    def __add__(s,o): o=o if isinstance(o,Du) else Du(o); return Du(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __sub__(s,o): o=o if isinstance(o,Du) else Du(o); return Du(s.a-o.a,s.b-o.b)
    def __mul__(s,o): o=o if isinstance(o,Du) else Du(o); return Du(s.a*o.a,s.a*o.b+s.b*o.a)
    __rmul__=__mul__
def det(M):
    n=len(M)
    if n==0: return Du(1)
    if n==1: return M[0][0]
    tot=Du(0)
    for j in range(n):
        minor=[row[:j]+row[j+1:] for row in M[1:]]
        term=M[0][j]*det(minor)
        tot = tot+term if j%2==0 else tot-term
    return tot
def gen(D):   # det(I+diag(z)D) mod z_i^2 = sum_T z^T det(D_T)
    n=len(D); out={}
    for k in range(n+1):
        for T in combinations(range(n),k):
            m=0
            for i in T: m|=1<<i
            out[m]=det([[D[i][j] for j in T] for i in T])
    return out
def mul(A,B):
    out={}
    for m1,c1 in A.items():
        for m2,c2 in B.items():
            if m1&m2: continue
            out[m1|m2]=out.get(m1|m2,Du(0))+c1*c2
    return out
def F(Ds,rs):
    n=len(Ds[0]); P={0:Du(1)}
    for D,r in zip(Ds,rs):
        G=gen(D)
        for _ in range(r): P=mul(P,G)
    return P[(1<<n)-1]
def rnd(): return Fr(random.randint(-9,9),random.randint(1,5))
def sym(n):
    M=[[Du(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            x=Du(rnd()); M[i][j]=x; M[j][i]=x
    return M
ok=True
for n in (2,3,4):
    rs=[2,4,2]; Ds=[sym(n) for _ in rs]
    F0=F(Ds,rs)
    # 1. dependence on weighted diagonal only: shift (D_nu)_ii by eps_nu with sum r_nu eps_nu=0
    eps=[Fr(3),Fr(-1),Fr(-1)]   # 2*3-4-2=0
    i=random.randrange(n)
    Ds2=[[row[:] for row in D] for D in Ds]
    for D,e in zip(Ds2,eps): D[i][i]=D[i][i]+e
    c1=(F(Ds2,rs).a==F0.a)
    # 2. Schur step: F(D[x,t]) = t F(D) - d/dv F(D+v[x])
    xs=[[rnd() for _ in range(n)] for _ in rs]; ts=[rnd() for _ in rs]
    t=sum(r*tt for r,tt in zip(rs,ts))
    aug=[]
    for D,x,tt in zip(Ds,xs,ts):
        A=[row[:]+[Du(x[i])] for i,row in enumerate(D)]; A.append([Du(v) for v in x]+[Du(tt)]); aug.append(A)
    Faug=F(aug,rs).a
    Dv=[[[D[i][j]+Du(0,x[i]*x[j]) for j in range(n)] for i in range(n)] for D,x in zip(Ds,xs)]
    dF=F(Dv,rs).b
    c2=(Faug==t*F0.a-dF)
    print("n=%d weighted-diagonal:%s  Schur F_aug=tF-d_[x]F:%s"%(n,c1,c2)); ok&=c1 and c2
# 3. n=2 closed form
rs=[2,4,6]; Ds=[sym(2) for _ in rs]
k1=sum(r*D[0][0].a for r,D in zip(rs,Ds)); k2=sum(r*D[1][1].a for r,D in zip(rs,Ds))
c3=(F(Ds,rs).a==k1*k2-sum(r*D[0][1].a**2 for r,D in zip(rs,Ds))); print("n=2 F=k1k2-sum r|q|^2:",c3); ok&=c3
# 4. section 6: D_nu = d_nu I + (q_nu/n) 11^T, sum r_nu d_nu = 1  =>  F = sum_b (n)_b/n^b e_b
def esym(vals,b):
    return sum(math.prod(c) for c in combinations(vals,b)) if b else Fr(1)
for n in (2,3,4):
    rs=[2,2,4]; q=[Fr(3,2),Fr(1,5),Fr(2,7)]; d=[Fr(1,4),Fr(1,8),Fr(1,16)]  # 2/4+2/8+4/16=1
    Ds=[[[Du((dd if i==j else 0)+qq/n) for j in range(n)] for i in range(n)] for dd,qq in zip(d,q)]
    rep=[qq for qq,r in zip(q,rs) for _ in range(r)]
    Vn=sum(Fr(math.perm(n,b),n**b)*esym(rep,b) for b in range(n+1))
    c4=(F(Ds,rs).a==Vn); print("sec6 n=%d V_n formula:%s  V_n=%s  prod(1+q)^r=%.6f"%(n,c4,float(Vn),math.prod(float(1+x) for x in rep))); ok&=c4
# 5. section 10: D_nu = c_nu 11^T with multiplicities m_nu => F = n! e_n
for n in (2,3,4):
    ms=[1,2,1,1]; c=[Fr(1,2),Fr(1,3),Fr(1,7),Fr(2,9)]
    Ds=[[[Du(cc) for j in range(n)] for i in range(n)] for cc in c]
    rep=[cc for cc,m in zip(c,ms) for _ in range(m)]
    c5=(F(Ds,ms).a==math.factorial(n)*esym(rep,n)); print("sec10 n=%d P_n=n!e_n:"%n,c5); ok&=c5
print("ALL OK" if ok else "FAILURE")
