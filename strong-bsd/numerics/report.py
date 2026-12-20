"""Build the numerical test tables from curves.json and sums.txt."""
import csv, json, math, itertools
from collections import Counter
from pathlib import Path
import mpmath as mp

mp.mp.dps=26
gam=float(mp.euler)
pi=math.pi
eg=math.exp(gam)
curves=json.loads(Path('curves.json').read_text())
rows=[x.split() for x in Path('sums.txt').read_text().splitlines()]

def lattice(A,cap):
    if not A: return [(0.,1)]
    B=mp.matrix(A)**-1
    r=len(A)
    sizes=[math.ceil(math.sqrt(float(B[i,i])*cap)) for i in range(r)]
    # Only dimensions <= 3 occur in this sample.
    h=Counter()
    a,b,c,d,e,f=[(A[i][j] if i<r and j<r else 0.)
                 for i,j in [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]]
    for i,j,k in itertools.product(*(range(-m,m+1) for m in sizes+[0]*(3-r))):
        z=a*i*i+b*j*j+c*k*k+2*(d*i*j+e*i*k+f*j*k)
        if z<=cap: h[z]+=1
    return sorted(h.items())

def theta(h,tau):
    return math.fsum(w*math.exp(-z/tau) for z,w in h if z<=46*tau)

def logZ(h,d,t):
    return math.log(d*math.fsum(w*math.exp(-pi*z/(eg*t)) for z,w in h if z<=t*t))

def phi(v):
    x=(v-1.01)/.98
    if x<.001 or x>.999: return 0.
    y=math.exp(-abs(1/(1-x)-1/x))
    return (1/(1-x)**2+1/x**2)*y/(1+y)**2/.98

# Gauss rule split at every truncation event, also subdividing smooth intervals.
# Accumulate Taylor coefficients of Z at left endpoint of each small cell.
def mean_logZ(h,d,T,n):
    if len(h)==1: return math.log(d)
    B=pi/(eg*T)
    events=[(math.sqrt(z)/T,z,w) for z,w in h if z<=4*T*T]
    j=0
    rule=((-0.7745966692414834,5/9),(0.,8/9),(.7745966692414834,5/9))
    total=0.
    for i in range(n):
        v=1+i/n
        end=1+(i+1)/n
        C=[0.]*10
        def add(z,w):
            t=w*math.exp(-B*z/v)
            for k in range(10):
                C[k]+=t
                t*=B*z/(k+1)
        for _,z,w in events[:j]: add(z,w)
        l=v
        while l<end:
            u=min(end,events[j][0]) if j<len(events) else end
            if u>l:
                for node,weight in rule:
                    x=(u+l+(u-l)*node)/2
                    zz=0.
                    for a in reversed(C): zz=zz*(1/v-1/x)+a
                    total+=weight*(u-l)/2*phi(x)*math.log(d*zz)
                l=u
            if j<len(events) and events[j][0]<=l:
                add(*events[j][1:])
                j+=1
    return total

def corr(s):
    s=mp.mpf(s)
    h0=1/mp.sqrt(mp.pi*s)
    return float(mp.quad(lambda t: (h0-mp.erf(t/(2*mp.sqrt(s)))/t)/mp.expm1(t), [0,1,5,mp.inf]))

def delta(L,v):
    # Delta from the total inverse-square moment and the oscillatory part through u<=50
    def osc(u):
        x=mp.mpf(L)*u
        return float(mp.cos(x)-x*mp.sin(x)+x*x*mp.ci(x))/u**2
    S=v['sum_u_inv2']
    rem=S-math.fsum(1/u**2 for u in v['zeros'])
    return 2/L**2*(S-math.fsum(map(osc,v['zeros']))),8*rem/(L**3*50)

def Dterm(L):
    return float((mp.zeta(2)-2*mp.fsum(mp.expint(3,k*L)/k**2 for k in range(1,1+math.ceil(42/L))))/L**2)

def save(name,arr):
    with open(name,'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(arr[0]),lineterminator='\n')
        w.writeheader()
        for row in arr: w.writerow({k:('%.15g'%v if isinstance(v,float) else v) for k,v in row.items()})

def main():
    R,V,TH=[],[],[]
    elog=math.fsum(phi(1+(i+.5)/10000)*math.log(1+(i+.5)/10000) for i in range(10000))/10000
    for label,v in curves.items():
        print(label,flush=True)
        n,r,d,c,reg=[v[k] for k in ('N','r','d','c','R')]
        b=v['cp']*v['omega']
        # h=1 is a benchmark only in ranks 2 and 3.
        h0=4 if label=='571a1' else 1
        a=gam+math.log(2*pi/math.sqrt(n))
        H=lattice(v['gram'],46*math.log(1e7))
        dual=lattice((mp.matrix(v['gram'])**-1).apply(float).tolist() if r else [],100)
        for tau in [.125,.25,.5,1,2,4,8,math.log(1e7)]:
            val=theta(H,tau)*d
            ratio=val*math.sqrt(reg)/(d*(pi*tau)**(r/2))
            star=theta(dual,1/(pi*pi*tau))
            TH.append(dict(curve=label,tau=tau,Theta=val,dual=star,poisson_diff=ratio-star))
        for kind,key,*vals in rows:
            if key!=label: continue
            if kind=='R':
                L,W,T,I,s,heat,err=map(float,vals)
                raw=W+r*(math.log(L)+gam-1.5)-math.log(c)
                de=raw-2*a/L+Dterm(L)
                dz,tail=delta(L,v)
                the=d*theta(H,L)
                rawRatio=math.exp(W)*the**2/((pi*math.exp(1.5-gam))**r*b*h0)
                q=heat-a/math.sqrt(pi*s)+corr(s)
                heatErr=q+r*(math.log(s)+gam)/2-math.log(c)
                pred=float(mp.fsum(mp.e1(s*u*u) for u in v['zeros']))
                heatRatio=math.exp(q)*(d*theta(H,s))**2*(math.sqrt(s*eg)/(pi*s))**r/(b*h0)
                R.append(dict(curve=label,L=L,T_L=T,W=W,integral=I,scale_diff=err,
                  W_error=raw,Delta=de,Delta_zeros=dz,tail_50=tail,Theta=the,riesz_ratio=rawRatio,
                  s=s,heat_error=heatErr,heat_untruncated_pred=pred,heat_ratio=heatRatio))
            else:
                T,local,forced,D,dD,df,P=map(float,vals)
                z=mean_logZ(H,d,T,128)
                diff=z-mean_logZ(H,d,T,64)
                logV=math.log(b*h0)-forced-math.log(2)/2-2*z
                mainU=forced+D+math.log(v['sym_good'])-math.log(b)
                odd=(r%2)*(math.log(math.sqrt(n)/(2*pi))-gam+elog+df+dD+v['sym_good_dlog'])*math.exp(-3*T)
                twist=math.log(2)/2+2*z+mainU
                V.append(dict(curve=label,T=T,log_Z=z,quad_diff=diff,log_local=local,log_forced=forced,
                     volume_log=logV,twist_main_log=twist,twist_target_log=math.log(float(v['M'])),
                     odd_linear=odd,smoothed_power_error=P+r*(math.log(T)+elog+gam)-math.log(c),
                     square_error=local-P+math.log(2)/2))
    save('riesz.csv',R); save('theta.csv',TH); save('means.csv',V)

if __name__=='__main__': main()
