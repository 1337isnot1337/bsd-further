"""Cross-check all twist components and even central values against square integrality."""
from pathlib import Path
import json,math
from cypari2 import Pari
p=Pari()
p.allocatemem(64000000,silent=True)
p.set_real_precision(24)
models={n+a+i:c for n,a,i,c,*_ in [line.split() for line in Path('gens.txt').read_text().splitlines()]}
curves=json.loads(Path('curves.json').read_text())
even=nonzero=0
maxdiff=0
for row in Path('afe.txt').read_text().splitlines():
    label,n,central,_=row.split()
    n=int(n)
    v=curves[label]
    A=p(f'e=ellinit({models[label]});f=ellminimalmodel(elltwist(e,{n}))')
    red=A.ellglobalred()
    assert int(red[0])==n*n*v['N']
    assert abs(float(p('f.omega[1]/e.omega[1]'))*math.sqrt(n)-1)<1e-13
    F=p.factor(n)
    prod=1
    for q in F[0]:
        prod*=1+int(p(f'#polrootsmod(4*x^3+e.b2*x^2+2*e.b4*x+e.b6,{q})'))
    assert int(red[2])==v['cp']*prod
    if v['r']%2==0:
        even+=1
        ratio=float(central)/float(A.ellbsd())
        square=round(math.sqrt(max(0,ratio)))**2
        nonzero+=bool(square)
        maxdiff=max(abs(ratio-square),maxdiff)
        assert abs(ratio-square)<1e-8
        if square: assert (square*prod)%(2**(v['r']+v['sha2_pairing_rank']))==0
    if (label,n)==('389a1',18673):
        print(label,n,A.ellrank(),flush=True)
    if (label,n)==('37a1',14209):
        # An independent odd-sign derivative check.
        val=A.ellanalyticrank(p('1e-8'))
        print(label,n,val,flush=True)
        assert int(val[0])==1 and abs(float(val[1])-float(central))<1e-10
print('even terms, positive, max square error',even,nonzero,maxdiff)
