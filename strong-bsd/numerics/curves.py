"""PARI invariants and zero sample. Run in directory containing gens.txt."""
from pathlib import Path
from cypari2 import Pari
import json, math

p=Pari()
p.allocatemem(96000000,silent=True)
p.set_real_precision(29)
data={}
for line in Path('gens.txt').read_text().splitlines():
    n,a,i,coeff,r,t,*pts=line.split()
    label=n+a+i
    n,r=int(n),int(r)
    e=p(f'e=ellinit({coeff})')
    red=e.ellglobalred()
    assert int(red[0])==n and red[1]==p('[1,0,0,0]')
    cp=int(red[2])
    tors=int(e.elltors()[0])
    assert math.prod(json.loads(t))==tors
    omega=p('e.omega[1]*(1+(e.disc>0))')
    assert abs(float(omega*cp/tors**2-e.ellbsd()))<1e-20
    points=[json.loads(x.replace(':',',')) for x in pts]
    assert all(z==1 and e.ellisoncurve([x,y]) for x,y,z in points)
    basis=[P[:2] for P in points[:r]]
    rank=e.ellrank()
    assert int(rank[0])==int(rank[1])==r
    if r:
        H=e.ellheightmatrix(basis)
        R=H.matdet()
        assert abs(float(e.ellheightmatrix(e.ellsaturation(basis,101)).matdet()/R-1))<1e-20
        gram=[[float(H[i,j]) for j in range(r)] for i in range(r)]
    else:
        gram,R=[],1
    ar,deriv=e.ellanalyticrank()
    assert int(ar)==r
    c=deriv/math.factorial(r)
    series=p(f'lfun(e,1+x+O(x^{r+3}))')
    assert abs(float(c-series[r]))<1e-20
    # Logarithmic expansion of completed L, central power removed.
    A=math.log(2*math.pi/math.sqrt(n))+0.57721566490153286
    assert abs(float(series[r+1]/c)-A)<1e-13
    S2=float(series[r+2]/c)+math.pi**2/12-A*A/2
    zeros=list(map(float,p('lfunzeros(e,[0.1,50],12)')))
    assert 0<sum(1/u**2 for u in zeros)<S2
    # Nonprimitive good-prime product for Sym^2 at 2+2x, with all bad factors removed.
    sym=p('S=lfunsympow(e,2); f=factor(ellglobalred(e)[1])[,1];'
          'lfun(S,2+2*x+O(x^2))/prod(i=1,#f,subst(lfuneuler(S,f[i]),x,f[i]^(-2-2*x+O(x^2))))')
    M=c*tors**2/(omega*R*cp)
    print(label, 'M=',M,'R=',R, 'u1=',zeros[0], 'Nz=',len(zeros),flush=True)
    data[label]=dict(N=n,r=r,d=tors,cp=cp,omega=float(omega),R=float(R),gram=gram,c=float(c),
        M=str(M),sha2_pairing_rank=int(rank[2]),sum_u_inv2=S2,zeros=zeros,
        sym_good=float(sym[0]),sym_good_dlog=float(sym[1]/sym[0]))
Path('curves.json').write_text(json.dumps(data,indent=2)+'\n')
