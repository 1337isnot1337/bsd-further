"""Test normalized theta and truncated theta ratios on a 2-isogeny pair."""
import json,math
from pathlib import Path
from cypari2 import Pari
from report import curves,theta,lattice,logZ,save
p=Pari()
p.set_real_precision(35)
n,a,i,coeff,r,t,*P=Path('pair.txt').read_text().split()
e=p('e=ellinit([0,1,0,-25,39])')
assert p('ellisogeny(e,[3,0],1)')==p(coeff)
f=p('f=ellinit('+coeff+')')
basis=[json.loads(x.replace(':',','))[:2] for x in P[:2]]
assert all(f.ellisoncurve(x) for x in basis)
assert list(map(int,f.ellrank()[:2]))==[2,2]
G=f.ellheightmatrix(basis)
assert abs(float(G.matdet()/f.ellheightmatrix(f.ellsaturation(basis,101)).matdet()-1))<1e-18
assert abs(float(f.ellbsd()/e.ellbsd()-1))<1e-18
assert int(f.elltors()[0])==2 and int(f.ellglobalred()[2])==8
print('period',p('f.omega[1]*(1+(f.disc>0))'),'height matrix',G,'reg',G.matdet())
A=lattice(curves['1088j1']['gram'],400)
B=lattice([[float(G[i,j]) for j in range(2)] for i in range(2)],400)
print('minima',A[1],B[1])
out=[]
for t in [.05,.125,.25,.5,.75,1.,1.5,2.,4.,8.]:
    h1=2*theta(A,t);h2=2*theta(B,t)
    out.append(dict(t=t,theta1=h1,theta2=h2,square_ratio=(h2/h1)**2,
          truncated_square_ratio=math.exp(2*(logZ(B,2,t)-logZ(A,2,t)))))
save('isogeny.csv',out)
