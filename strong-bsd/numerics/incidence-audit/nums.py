from math import log,pi,sqrt,tan,exp,prod,fsum
from cypari2 import Pari
p=Pari();p.allocatemem(64000000,silent=True);p.set_real_precision(33)
p("default(nbthreads,1)")
E=p('e=ellinit([0,0,1,-1,0])')
omega=2*float(p('e.omega[1]'))
def h(t):
    a=t.numerator().python();b=t.denominator().python()
    return log(a*a+b*b)/2
def entry(n):
    if n==0:return 0.
    x,y=E.ellmul([0,0],n)
    return h(x)+(h(y/x) if x else 0. if y==-1 else log(2)/2)
hs={n:entry(n) for n in range(-150,151)}
def theta(u,M):return fsum(exp(-u*t) for n,t in hs.items() if abs(n)<=M)
S=[2,37];kap=prod(1-1/v for v in S);e=pi/2*prod(1-1/v**2 for v in S)
plist=[(int(v),int(E.ellap(v))) for v in p.primes([3,20000]) if v!=37]
def raw(u,P,M,J):
    Z=T=1.
    for v,ap in plist:
        if v>P:break
        l=1/v;t=v**(-u)
        def fac(x):return 1-l*ap*x+l*x*x
        for j in range(1,J+1):
            x=t**(2*j-1);y=t**(2*j)
            Z/=((1+y)*(1+l*y)*((1-x)*(1-l*x))**2)
            T*=fac(x)/fac(y)/((1-x)*(1-l*x)*(1-y*y)*(1-l*l*y*y))
    a=kap*Z*theta(u,M);b=e*e*T
    print('raw',u,P,M,J,theta(u,M),a,b,a/b)
for u in (4.,3.,2.25):
    raw(u,199,10,4);raw(u,19997,24,12)
p("lf=lfuninit(e,[1,41,0])")
p('zz(x)=zeta(x)*(1-2^(-x))*(1-37^(-x))')
p('ll(x)=lfun(lf,1+x)*(1+2^(-x)+2^(-1-2*x))*(1+37^(-1-x))')
def small(n):
    u=4/n
    p('h=4/%d'%n)
    res=p(1)
    pref=tan(pi/4/u)*sqrt(float(p('zz(2)'))/2)*sqrt(prod(4*u*log(v)/pi for v in S))*sqrt(2.5*38/37)
    for j in range(1,5*n+1):
        res*=p('j=%d; zz(4*j*h)/zz((4*j-2)*h)*zz(2+4*j*h)/zz(2+(4*j-2)*h)*ll(2*j*h)/ll((2*j-1)*h)'%j)
        if j in [3*n,5*n]:
            M=100 if j==3*n else 150
            a=theta(u,M);b=float(res)*pref
            print('small',n,j,M,a,float(res),b,(a/b)**2/omega,flush=True)
for n in [21,53,133]:small(n)
