"""Check (U), (6), and the unmodified heat weights on all primes through 10^7."""
from report import *
from math import comb,factorial
def mean_log(m):
    # Integrate log on the cube by repeated primitives.
    return float(mp.fsum((-1)**k*comb(m,k)*(2*m-k)**m*(mp.log(2*m-k)-mp.harmonic(m))
                          for k in range(m+1))/factorial(m))
out=[]
for row in Path('uniform.txt').read_text().splitlines():
    label,m,P,local,heat=row.split()
    m=int(m)
    P,local,heat=map(float,[P,local,heat])
    ell=mean_log(m)
    tau=math.exp(gam+ell)/pi
    v=curves[label]
    r,c,b=v['r'],v['c'],v['omega']*v['cp']
    H=lattice(v['gram'],46*tau)
    ratio=math.exp(P)*(theta(H,tau)*v['d'])**2/b
    finite=math.exp(P)*(sum(w*math.exp(-h/tau) for h,w in H if h<=m*m)*v['d'])**2/b
    # Volume using the exact full Gaussian main term instead of the small truncation.
    lin=local+math.log(2)/2+r*(gam+ell)-math.log(c)
    s={4:.5,6:1.,8:2.}[m]
    a=gam+math.log(2*pi/math.sqrt(v['N']))
    err=heat-a/math.sqrt(pi*s)+corr(s)+r*(math.log(s)+gam)/2-math.log(c)
    pred=float(mp.fsum(mp.e1(s*u*u) for u in v['zeros']))
    out.append(dict(curve=label,m=m,tau=tau,P_m=P,U=ratio,U_truncated=finite,
       log_error=P+r*(gam+ell)-math.log(c),local_log_error=lin,s=s,heat_log_error=err,
       predicted=pred,heat_minus_pred=err-pred))
save('uniform.csv',out)
