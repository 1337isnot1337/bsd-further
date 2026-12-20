"""Rational interval check of two Gram matrices, given the listed bases."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import json
# 2*atanh(1/3)=log 2
s0=sum(2*F(1,3)**(2*k+1)/(2*k+1) for k in range(10))
lo=F(69314,100000)
hi=F(69315,100000)
assert lo<s0 and s0+3*F(1,3)**21<hi

def height(x,a,b,k=7):
    u,v=x.numerator,x.denominator
    for j in range(k):
        m=u**4-2*a*u*u*v*v-8*b*u*v**3+(a*a-4*b)*v**4
        n=4*v*(u**3+u*u*v+a*u*v*v+b*v**3)
        g=gcd(m,n)
        u,v=m//g,n//g
        assert v>0
    bits=max(abs(u),v).bit_length()
    return ((bits-1)*lo-F(72,3))/4**k,(bits*hi+F(72,3))/4**k

for source in ['gens.txt','pair.txt']:
    line=next(l for l in Path(source).read_text().splitlines() if l.startswith('1088 j '))
    _,_,i,c,_,_,P,Q,_=line.split()
    _,_,_,a,b=json.loads(c)
    x,y,z=map(int,P[1:-1].split(':'))
    u,v,w=map(int,Q[1:-1].split(':'))
    assert z==w==1
    A,B,S=[height(F(t),a,b) for t in (x,u,F(y-v,x-u)**2-1-x-u)]
    C=((S[0]-A[1]-B[1])/2,(S[1]-A[0]-B[0])/2)
    assert B[0]>A[1]>0 and A[0]>2*max(map(abs,C))
    assert (A[0]>F(9,16) if i=='1' else A[1]<F(9,16))
    print(i,*(tuple(float(x) for x in s) for s in (A,B,C)))

# Independent search for short points. The input lists below are two exact
# polynomial certificates for each numerator and denominator, checked here.
from math import isqrt
for a,b,e,root,cert in [
    (-25,39,21,3,[
      [17408,69620,-98136,-207324,-17405,-175661,279941,623301],
      [0,-12,-8,404,3,-1,125,-1103]]),
    (-65,-161,32,-7,[
      [2367488,-2262700,-101725816,-210814044,565675,-52077581,-547243419,-1593872019],
      [0,-12,-8,1044,3,-1,325,4217]])]:
    forms=[[1,0,-2*a,-8*b,a*a-4*b],[0,4,4,4*a,4*b]]
    rows=[[0]*j+c+[0]*(3-j) for c in forms for j in range(4)]
    for coeff,k in zip(cert,[0,7]):
        assert sum(map(abs,coeff))<2**e
        assert [sum(co*row[i] for co,row in zip(coeff,rows)) for i in range(8)]==[
            cert[0][0] if i==k else 0 for i in range(8)]
    # H <= log 2 implies h_x <= (1+e/3)*log 2.
    cap=2**(1+(e+2)//3)
    points=[]
    for den in range(1,isqrt(cap)+1):
        v=den*den
        for u in range(-cap,cap+1):
            if gcd(u,v)!=1:continue
            rhs=u**3+u*u*v+a*u*v*v+b*v**3
            if rhs<0 or isqrt(rhs)**2!=rhs:continue
            if rhs==0:
                assert u==root and v==1
                continue
            x=F(u,v)
            if height(x,a,b,4)[0]>hi:continue
            L,U=height(x,a,b)
            assert L>(F(6327,10000) if a==-25 else F(4787,10000))
            if L<=hi:points.append((str(x),float(L),float(U)))
    print('cap',cap,'all possible short non-torsion x',points)
