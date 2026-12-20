from fractions import Fraction as R
from collections import Counter
def run(p):
 N=p+1; z=R(1,p)
 def grid(k):
    m=p**k
    return [(x,1) for x in range(m)]+[(1,x) for x in range(0,m,p)]
 def value(v,w):
    x,y=v;t,u=w
    return x*x*u*u-x*y*t*t-y*y*(t*u+u*u)
 def fiber(w,tr):
    x,y=w
    if tr:return -x*y,-y*y,x*x-y*y
    return y*y,-x*x,-x*y-y*y
 def stable(a,b,c,m):
    # columns (l,0),(h,n), T=[[0,-c],[a,b]]
    n=1
    while n<=m:
      l=m//n
      if (a*l)%n==0:
       for h in range(l):
        t=a*h+b*n
        if t%n==0 and (h*(a*l//n))%l==0 and (c*n+h*(t//n))%l==0:
            yield l,n,h
      n*=p
 def roots(a,b,c,m):
    d=set()
    for l,n,h in stable(a,b,c,m):
       if n==1:d.add((h,1))
       elif l==1:d.add((1,0))
       elif h%p:d.add((1,n*pow(h,-1,m)%m))
    return d
 def belongs(x,y,L):
    l,n,h=L
    return y%n==0 and (x-y//n*h)%l==0
 def incidence(v,w,tr):
    return value(w,v) if tr else value(v,w)
 def red(v,d):return (v[0]%p**d,v[1]%p**d)
 G=grid(1);n=sum(value(v,w)%p==0 for v in G for w in G)
 print('prime',p,'points',n,'trace',N-n)
 c0=-z*n/N**2
 c=(1+z)**2-z*z*(N-n)-z*n-2
 print('tie',c0,c)
 cnt=Counter(); total=0
 def check(idx,t,u):
    nonlocal total
    assert t==u,(p,idx,t,u)
    cnt[idx]+=1;total+=t
 for i in range(5):
    for j in range(5-i):check((i,j,0),z**(i+j),z**i*z**j)
 for k in range(1,5):
    m=p**k; V=grid(k); ls={}
    for w in V:
       abc=fiber(w,False)
       rs=roots(*abc,m)
       if k<=3:ls[w]=list(stable(*abc,m))
       for v in V:
           check((0,0,k),int(v in rs),int(value(v,w)%m==0))
    if k==4:continue
    stats=[{},{}]
    for tr in range(2):
     for w in V:
       L=list(stable(*fiber(w,tr),m)) if tr else ls[w]
       num=Counter(red(x,k-1) for x in V if k>=2 and incidence(x,w,tr)%m==0)
       modp=sum(incidence(x,w,tr)%p==0 for x in G)
       full=sum(incidence(x,w,tr)%m==0 for x in V)
       for v in V:
        for i in range(1,5-k):
            brute=z**i*sum(belongs(p**i*v[0],p**i*v[1],h) for h in L)
            if i==1:stats[tr][v,w]=brute
            if k==1:formula=z**i*modp
            if k==2:formula=z+z*num[red(v,1)] if i==1 else z**2*(1+full)
            if k==3:formula=z*num[red(v,2)]+z*(incidence(v,w,tr)%p==0)
            check((0,i,k) if tr else (i,0,k),brute,formula)
    if k==3:continue
    # sum lifted incidences in each pair of residue classes, and compute projected recursion separately
    discs=Counter((red(v,1),red(w,1)) for v in V for w in V if value(v,w)%m==0)
    for v in V:
     for w in V:
        if k==1:
            rec=(1+z)*sum(stats[1][w,x] for x in V)/N
            for i,j in [(1,1),(2,1),(1,2)]:
                check((i,j,1),z**(i+j)*sum(discs.values()),rec*z**(i+j-2))
        else:
            rec=sum(stats[1][w,x] for x in V if red(x,1)==red(v,1))/p-sum(stats[1][w,x] for x in V)/len(V)
            rec+=sum(stats[0][x,y] for x in V for y in V if red(y,1)==red(w,1))/(p*len(V))-sum(stats[0].values())/len(V)**2
            check((1,1,2),z*z*discs[red(v,1),red(w,1)]+c0,rec)
            assert rec+c-c0==z*(value(v,w)%p==0)+c
    print('k',k,'K',sum(discs.values()))
 print('Ktotals',[n*p**(k-1) for k in range(1,5)],'coefficients',len(cnt),'comparisons',sum(cnt.values()),'sum',total)
for p in (5,7):run(p)
