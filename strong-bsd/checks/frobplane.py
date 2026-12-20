#!/usr/bin/env python3
# Independent check of lattice.md section 4, equation (6):
#   E(F_{p^j}) ~ T/(F^j-1)T  with  T = Z + Z(varpi-c)/b,  F = multiplication by varpi,
# where b = prod_{l != p} l^{e_l}, e_l = largest e with Frobenius scalar on E[l^e].
# b is computed from its DEFINITION (division polynomials), not from the group structure.
# Group structures of E(F_{p^j}) are computed by explicit point arithmetic.
import sys, math, random
from math import gcd
random.seed(1)

# ---------- polynomials over F_p (lists, low degree first) ----------
def ptrim(a):
    while a and a[-1] == 0: a.pop()
    return a
def padd(a,b,p):
    n=max(len(a),len(b)); return ptrim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(n)])
def psub(a,b,p):
    n=max(len(a),len(b)); return ptrim([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%p for i in range(n)])
def pmul(a,b,p):
    if not a or not b: return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
    return ptrim(r)
def pscal(a,s,p): return ptrim([(x*s)%p for x in a])
def pmod(a,m,p):
    a=a[:]; inv=pow(m[-1],-1,p); dm=len(m)-1
    while len(a)-1>=dm and a:
        k=len(a)-1-dm; q=(a[-1]*inv)%p
        for i in range(len(m)): a[i+k]=(a[i+k]-q*m[i])%p
        ptrim(a)
    return a
def ppowmod(base,e,m,p):
    r=[1]; b=pmod(base,m,p)
    while e:
        if e&1: r=pmod(pmul(r,b,p),m,p)
        b=pmod(pmul(b,b,p),m,p); e>>=1
    return r

def divpolys(A,B,p,nmax):
    f=[B%p,A%p,0,1]
    P={0:[],1:[1],2:[2%p],
       3:ptrim([(-A*A)%p,(12*B)%p,(6*A)%p,0,3%p]),
       4:ptrim([(4*(-8*B*B-A**3))%p,(4*(-4*A*B))%p,(4*(-5*A*A))%p,(4*20*B)%p,(4*5*A)%p,0,4%p])}
    f2=pmul(f,f,p); inv2=pow(2,-1,p)
    def cube(a): return pmul(a,pmul(a,a,p),p)
    for n in range(5,nmax+1):
        if n%2:
            m=(n-1)//2
            t1=pmul(P[m+2],cube(P[m]),p); t2=pmul(P[m-1],cube(P[m+1]),p)
            if m%2==0: t1=pmul(f2,t1,p)
            else: t2=pmul(f2,t2,p)
            P[n]=psub(t1,t2,p)
        else:
            m=n//2
            t=psub(pmul(P[m+2],pmul(P[m-1],P[m-1],p),p),pmul(P[m-2],pmul(P[m+1],P[m+1],p),p),p)
            P[n]=pscal(pmul(P[m],t,p),inv2,p)
    return f,P

def frob_scalar_on(A,B,p,m):
    """True iff Frobenius acts as a scalar on E[m], E: y^2=x^3+Ax+B over F_p (p>=5, gcd(m,p)=1)."""
    f,P=divpolys(A,B,p,2*m+2)
    Q = P[m] if m%2 else pmul(f,P[m],p)
    xp=ppowmod([0,1],p,Q,p)
    for c in range(1,m):
        if gcd(c,m)!=1 or (c*c-p)%m: continue
        if c==1:
            num=[0,1]; den=[1]
        elif c%2:
            num=psub(pmul([0,1],pmul(P[c],P[c],p),p), pmul(f,pmul(P[c-1],P[c+1],p),p),p); den=pmul(P[c],P[c],p)
        else:
            den=pmul(f,pmul(P[c],P[c],p),p); num=psub(pmul([0,1],den,p), pmul(P[c-1],P[c+1],p),p)
        if not pmod(psub(pmul(xp,den,p),num,p),Q,p): return True
    return False

# ---------- finite fields F_{p^j}, elements coded as integers in base p ----------
class Fq:
    def __init__(s,p,j):
        s.p=p; s.j=j; s.q=p**j
        if j==1: s.mod=None
        else:
            # monic irreducible of degree j<=3: no roots in F_p
            for cand in range(p**j):
                co=[(cand//p**i)%p for i in range(j)]+[1]
                if all(sum(co[i]*pow(x,i,p) for i in range(j+1))%p for x in range(p)): s.mod=co; break
        # exp/log tables via a generator
        s.exp=None
        for g in range(2,s.q):
            tab=[1]; x=1; ok=True
            for _ in range(s.q-2):
                x=s._mulslow(x,g)
                if x==1: ok=False; break
                tab.append(x)
            if ok: s.exp=tab; break
        if s.q==2: s.exp=[1]
        s.log={v:i for i,v in enumerate(s.exp)}
        s.n=s.q-1
    def dec(s,a): return [(a//s.p**i)%s.p for i in range(s.j)]
    def enc(s,v): return sum(v[i]*s.p**i for i in range(s.j))
    def _mulslow(s,a,b):
        if s.j==1: return a*b%s.p
        r=pmul(s.dec(a),s.dec(b),s.p)
        r=pmod(r,s.mod,s.p) if r else []
        r=r+[0]*(s.j-len(r)); return s.enc(r)
    def add(s,a,b):
        p=s.p
        if s.j==1: return (a+b)%p
        r=0; m=1
        for _ in range(s.j):
            r+=((a%p+b%p)%p)*m; a//=p; b//=p; m*=p
        return r
    def neg(s,a):
        p=s.p
        if s.j==1: return (-a)%p
        r=0; m=1
        for _ in range(s.j):
            r+=((-(a%p))%p)*m; a//=p; m*=p
        return r
    def sub(s,a,b): return s.add(a,s.neg(b))
    def mul(s,a,b):
        if a==0 or b==0: return 0
        return s.exp[(s.log[a]+s.log[b])%s.n]
    def inv(s,a): return s.exp[(-s.log[a])%s.n]
    def lift(s,c): return c%s.p   # element of the prime field

def curve_points(K,ai):
    a1,a2,a3,a4,a6=[K.lift(c) for c in ai]; pts=[None]
    for x in range(K.q):
        x2=K.mul(x,x); g=K.add(K.add(K.mul(x2,x),K.mul(a2,x2)),K.add(K.mul(a4,x),a6))
        h=K.add(K.mul(a1,x),a3)
        for y in range(K.q):   # brute force in y is fine only for small q; use it when q<=64
            pass
        break
    return None

def make_group(K,ai):
    a1,a2,a3,a4,a6=[K.lift(c) for c in ai]
    add,sub,mul,inv,neg=K.add,K.sub,K.mul,K.inv,K.neg
    two=K.lift(2); three=K.lift(3)
    def negp(P):
        if P is None: return None
        x,y=P; return (x, sub(neg(y), add(mul(a1,x),a3)))
    def addp(P,Q):
        if P is None: return Q
        if Q is None: return P
        x1,y1=P; x2,y2=Q
        if x1==x2:
            if add(add(y1,y2),add(mul(a1,x2),a3))==0: return None
            num=add(add(mul(three,mul(x1,x1)),mul(mul(two,a2),x1)),sub(a4,mul(a1,y1)))
            den=add(add(mul(two,y1),mul(a1,x1)),a3)
            lam=mul(num,inv(den))
            nu=mul(add(sub(neg(mul(mul(x1,x1),x1)),0),add(mul(a4,x1),sub(add(mul(two,a6),0),mul(a3,y1)))),inv(den))
        else:
            lam=mul(sub(y2,y1),inv(sub(x2,x1)))
            nu=mul(sub(mul(y1,x2),mul(y2,x1)),inv(sub(x2,x1)))
        x3=sub(sub(add(mul(lam,lam),mul(a1,lam)),a2),add(x1,x2))
        y3=sub(neg(mul(add(lam,a1),x3)),add(nu,a3))
        return (x3,y3)
    def smul(k,P):
        R=None
        while k:
            if k&1: R=addp(R,P)
            P=addp(P,P); k>>=1
        return R
    # enumerate points
    pts=[None]
    if K.p==2 or K.q<=64:
        for x in range(K.q):
            x2=mul(x,x); g=add(add(mul(x2,x),mul(a2,x2)),add(mul(a4,x),a6)); h=add(mul(a1,x),a3)
            for y in range(K.q):
                if add(mul(y,y),mul(h,y))==g: pts.append((x,y))
    else:
        sq={}
        for y in range(K.q): sq.setdefault(mul(y,y),[]).append(y)
        i2=inv(two); four=K.lift(4)
        for x in range(K.q):
            x2=mul(x,x); g=add(add(mul(x2,x),mul(a2,x2)),add(mul(a4,x),a6)); h=add(mul(a1,x),a3)
            D=add(mul(h,h),mul(four,g))
            for s_ in sq.get(D,[]):
                pts.append((x, mul(sub(s_,h),i2)))
    return pts,addp,smul,negp

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def point_order(P,N,fac,smul):
    o=N
    for r in fac:
        while o%r==0 and smul(o//r,P) is None: o//=r
    return o

def group_structure(K,ai,pred=None):
    pts,addp,smul,negp=make_group(K,ai); N=len(pts); fac=factor(N)
    sample=pts[1:] if N<=700 else random.sample(pts[1:],300)
    e=1
    for P in sample:
        o=point_order(P,N,fac,smul); e=e*o//gcd(e,o)
    n1=N//e
    rigorous = (N<=700)
    if not rigorous:
        # lcm of sampled orders divides the true exponent, so true n1 divides n1.
        # certify n1: all of E[n1] is rational iff exactly n1^2 points are killed by n1.
        cnt=sum(1 for P in pts if smul(n1,P) is None)
        rigorous = (cnt==n1*n1)
    return N,(n1,e),rigorous,pts,smul

def snf2(Mx):
    (a,b),(c,d)=Mx; g=gcd(gcd(abs(a),abs(b)),gcd(abs(c),abs(d))); det=abs(a*d-b*c)
    return (g,det//g)
def mmul(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]

def short_model(ai,p):
    a1,a2,a3,a4,a6=ai
    b2=a1*a1+4*a2; b4=2*a4+a1*a3; b6=a3*a3+4*a6
    c4=b2*b2-24*b4; c6=-b2**3+36*b2*b4-216*b6
    return (-27*c4)%p, (-54*c6)%p

def analyse(name,ai,N_cond,primes,jmax_of):
    rows=[]; bad=0
    for p in primes:
        if N_cond%p==0: continue
        K1=Fq(p,1); N1,gs1,rig1,pts1,smul1=group_structure(K1,ai)
        a=p+1-N1; Delta=a*a-4*p
        # b from the definition
        b=1
        for l in factor(abs(Delta)):
            if l==p: continue
            e=0
            while Delta%(l**(2*(e+1)))==0:
                m=l**(e+1)
                if p>=5:
                    A,B=short_model(ai,p); ok=frob_scalar_on(A,B,p,m)
                    if m==2:   # cross-check with rational 2-torsion count
                        n2tors=sum(1 for P in pts1 if P is not None and smul1(2,P) is None)
                        assert ok==(n2tors==3),(name,p,ok,n2tors)
                else:
                    assert m==2,(name,p,m)
                    ok=(sum(1 for P in pts1 if P is not None and smul1(2,P) is None)==3)
                if not ok: break
                e+=1
            b*=l**e
        cs=[c for c in range(b) if (2*c-a)%b==0 and (c*c-a*c+p)%(b*b)==0]
        assert len(cs)>=1,(name,p,a,b)
        c=cs[0]
        F=[[c,((a-c)*c-p)//b],[b,a-c]]
        assert F[0][0]+F[1][1]==a and F[0][0]*F[1][1]-F[0][1]*F[1][0]==p and ((a-c)*c-p)%b==0
        F0=[[0,-p],[1,a]]
        Fj=[[1,0],[0,1]]; F0j=[[1,0],[0,1]]
        for j in range(1,jmax_of(p)+1):
            Fj=mmul(Fj,F); F0j=mmul(F0j,F0)
            pred=snf2([[Fj[0][0]-1,Fj[0][1]],[Fj[1][0],Fj[1][1]-1]])
            comp=snf2([[F0j[0][0]-1,F0j[0][1]],[F0j[1][0],F0j[1][1]-1]])
            if j==1: Nj,gs,rig=N1,gs1,rig1
            else:
                K=Fq(p,j); Nj,gs,rig,_,_=group_structure(K,ai)
            ok=(gs==pred)
            if not ok: bad+=1
            rows.append((p,a,Delta,b,c,j,Nj,gs,pred,comp,ok,rig))
    return rows,bad

if __name__=="__main__":
    curves=[("37a1",[0,0,1,-1,0],37),("389a1",[0,1,1,-2,0],389),("11a1",[0,-1,1,-10,-20],11),("5077a1",[0,0,1,-7,6],5077)]
    primes=[q for q in range(2,60) if all(q%d for d in range(2,int(q**.5)+1))]
    def jmax(p): return 3 if p<=13 else 2
    tot=0; totbad=0; nontriv=0; compfail=0; nonrig=0
    for name,ai,Nc in curves:
        rows,bad=analyse(name,ai,Nc,primes,jmax)
        for r in rows:
            p,a,D,b,c,j,Nj,gs,pred,comp,ok,rig=r
            tot+=1; totbad+=(not ok); nonrig+=(not rig)
            if b>1: nontriv+=1
            if comp!=gs: compfail+=1
            if b>1 or not ok or comp!=gs:
                print(f"{name} p={p} a_p={a} Delta={D} b={b} c={c} j={j} #E={Nj} group={gs} (F^j-1)={pred} companion={comp} {'OK' if ok else 'MISMATCH'}{'' if rig else ' (sampled)'}")
        print(f"# {name}: {len(rows)} cases, mismatches {bad}")
    print(f"TOTAL cases {tot}, mismatches {totbad}, cases with b>1: {nontriv}, cases where companion matrix (b=1) is wrong: {compfail}, not fully certified: {nonrig}")
