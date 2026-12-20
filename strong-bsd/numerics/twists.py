"""Evaluate the genuinely finite twist statistic with small X and sparse progressions."""
from report import *
afe={}
for line in Path('afe.txt').read_text().splitlines():
    label,n,x,diff=line.split()
    afe[label,int(n)]=float(x)
out=[]
for label,v in curves.items():
    N,r,d,b=v['N'],v['r'],v['d'],v['omega']*v['cp']
    H=lattice(v['gram'],4.)
    scales=[.75,.765,.78]
    if N==5077: scales.append(math.log(math.log(243697/1.5))/3)
    for T in scales:
        X=math.exp(math.exp(3*T))
        # At the supplemental T narrow only phi to keep H(t)=24N throughout.
        high=1.9 if T>.82 else 1.99
        assert T*high<math.log(5)
        a=[(n,x) for (k,n),x in afe.items() if k==label and 1.01<n/X<1.99]
        # Independently check the squarefree list from the C++ code.
        sf=[n for n in range(24*N+1,int(1.99*X)+1,24*N) if n>1.01*X
            and all(n%(i*i) for i in range(2,math.isqrt(n)+1))]
        assert sf==[n for n,x in a]
        if high==1.99: z=mean_logZ(H,d,T,128)
        else:
            # Change variables to the standard phi and integrate with explicit jump locations.
            knots=[1.01,1.99]+[1.5+(math.sqrt(y)/T-1.5)*.98/.8 for y,_ in H if 1.1*T<math.sqrt(y)<1.9*T]
            knots=sorted(set(knots))
            z=0.
            # Gauss quadrature on subintervals within each smooth interval.
            for l,u in zip(knots,knots[1:]):
                n=math.ceil((u-l)*150)
                for j in range(n):
                    for q,w in [(-math.sqrt(.6),5/9),(0,8/9),(math.sqrt(.6),5/9)]:
                        t=l+(u-l)*(j+(1+q)/2)/n
                        z+=(u-l)/n*w/2*phi(t)*logZ(H,d,T*(1.5+(t-1.5)*.8/.98))
        W=math.fsum(phi(n/X)*x for n,x in a if x>1e-10)
        assert all(x>=-1e-10 for n,x in a)
        U=W*24*N/(2*X*b*math.log(X)**(r%2))
        out.append(dict(curve=label,T=T,X=X,H=24*N,phi_high=high,terms=len(a),
            nonzero=sum(x>1e-10 for n,x in a),U_X=U,mean_logZ=z,exp_twist=math.sqrt(2)*math.exp(2*z)*U,
            target=float(v['M'])))
save('twists.csv',out)
