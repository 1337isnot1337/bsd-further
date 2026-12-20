#!/usr/bin/env python3
# Floating-point check of lattice.md (11) (equivalently Goldfeld's sqrt(2) with the smooth log-cutoff mean):
#   int phi(v) [ sum_{p<=e^{Tv}} log(n_p/p) - r log(Tv) - r*gamma - (1/2) log 2 ] dv  ->  -log c_r .
# a_p by direct point counts (quadratic-residue table); c_r taken from L4's curves.json (L-function side).
import json, math, numpy as np
G=0.5772156649015329
cur=json.load(open('../numerics/curves.json'))
ainv={'11a1':[0,-1,1,-10,-20],'37a1':[0,0,1,-1,0],'389a1':[0,1,1,-2,0],'5077a1':[0,0,1,-7,6]}
TMAX=5.25; XMAX=int(math.exp(2*TMAX))+1
sieve=np.ones(XMAX+1,bool); sieve[:2]=False
for i in range(2,int(XMAX**.5)+1):
    if sieve[i]: sieve[i*i::i]=False
primes=np.nonzero(sieve)[0]
def ap(ai,p):
    a1,a2,a3,a4,a6=ai
    if p==2:
        n=1
        for x in range(2):
            for y in range(2):
                if (y*y+a1*x*y+a3*y-(x**3+a2*x*x+a4*x+a6))%2==0: n+=1
        return 3-n
    x=np.arange(p,dtype=np.int64)
    D=((a1*x+a3)%p)**2+4*((((x*x)%p)*x)%p+a2*((x*x)%p)+a4*x+a6)
    D%=p
    qr=np.zeros(p,np.int8); qr[(x*x)%p]=1
    chi=2*qr.astype(np.int64)-1; chi[0]=0
    return -int(chi[D].sum())
def phi_w(n=4001):
    v=np.linspace(1,2,n)[1:-1]
    w=np.exp(-1.0/((v-1)*(2-v)))
    return v,w/w.sum()
v,w=phi_w()
for name in ['11a1','37a1','389a1','5077a1']:
    ai=ainv[name]; r=cur[name]['r']; c=cur[name]['c']
    logs=np.array([math.log((p+ (1 if cur[name]['N']%p else 0) - ap(ai,int(p)))/p) for p in primes])
    cum=np.cumsum(logs); lp=np.log(primes)
    out=[]
    for T in (3.0,3.75,4.5,5.25):
        idx=np.searchsorted(lp,T*v,side='right')
        S=np.where(idx>0,cum[np.maximum(idx-1,0)],0.0)
        val=float((w*(S-r*np.log(T*v)-r*G-0.5*math.log(2))).sum())
        out.append((T,val+math.log(c)))
    print(name,'r=%d'%r,'  residual (should -> 0; dropping sqrt2 would shift it by +0.3466):',
          '  '.join('T=%.2f: %+.5f'%o for o in out))
