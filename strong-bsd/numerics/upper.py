"""One-sided finite heat estimate for log c with no sampled-zero input."""
from report import *
from cypari2 import Pari
p=Pari()
models={n+a+i:c for n,a,i,c,*_ in [line.split() for line in Path('gens.txt').read_text().splitlines()]}
def budget(label,v,a):
    # T0=5, incl. every prime power below exp(5)
    T=5.
    E=p.ellinit(p(models[label]))
    integral=0.
    for q in map(int,p.primes([2,148])):
        ap=int(E.ellap(q))
        A,B=2,ap
        k=q
        while k<=148:
            integral-=math.log(q)*B/k*(T-math.log(k))**2/2
            A,B=B,ap*B-(q if v['N']%q else 0)*A
            k*=q
    J=(integral-v['r']*T**3/6-a*T*T/2+mp.zeta(2)*T-mp.zeta(3)+mp.polylog(3,mp.exp(-T)))/T**3
    assert 0<J<.25
    return float(J)*T*T

def adjust(L,s,Tstat,r,a):
    F=Tstat*L**2/2
    g=F-r*L*L/2-a*L+mp.zeta(2)-mp.polylog(2,mp.exp(-L))
    def k(t): return mp.erfc(t/(2*mp.sqrt(s)))/t
    kp=-(mp.exp(-L*L/(4*s))/mp.sqrt(mp.pi*s)+k(L))/L
    der=r*L+a+mp.log1p(-mp.exp(-L))
    tail=mp.quad(lambda t:k(t)*(r+1/mp.expm1(t)),[L,L+2,L+10,mp.inf])
    return float(-g*kp-k(L)*der-tail),float(kp)

if __name__=='__main__':
    rows=[x.split() for x in Path('upper_sums.txt').read_text().splitlines()]
    out=[]
    for label,v in curves.items():
        a=gam+math.log(2*pi/math.sqrt(v['N']))
        C=budget(label,v,a)
        for kind,key,*vals in rows:
            if key!=label or kind!='R':continue
            L,W,T,I,s,heat,err=map(float,vals)
            if L<8:continue
            delta,kp=adjust(L,s,T,v['r'],a)
            est=heat-a/math.sqrt(pi*s)+corr(s)+v['r']*(math.log(s)+gam)/2+delta
            bound=C/s*math.exp(-s/C)-4*C*kp
            value=est-math.log(v['c'])
            assert -3e-14<value<bound+3e-14 and C>=v['sum_u_inv2']
            out.append(dict(curve=label,L=L,s=s,C=C,log_upper=est,error=value,bound=bound))
    save('upper.csv',out)
