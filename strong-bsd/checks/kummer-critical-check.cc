// Finite checks for ../notes/kummer-{critical,gaussian}.md.
// The 389a1 Gram matrix is rounded data from ../numerics/curves.json.
// The Gaussian comparisons are numerical, not interval arithmetic.
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <numbers>
#include <stdexcept>
#include <vector>

using I = boost::multiprecision::cpp_int;
using R = long double;
constexpr R pi = std::numbers::pi_v<R>;

void check(bool ok) {
    if (!ok) throw std::runtime_error("check failed");
}

void products() {
    I up=1, lo=1, den=1, lo120=1, den120=1;
    int count=0;
    for (long p=5; p<=300; ++p) {
        bool prime=true;
        for (int k=2;k*k<=p;++k) if (p%k==0) prime=false;
        if (!prime) continue;
        ++count;
        long s=std::sqrt(1000000L*p);
        check(s*s<=1000000L*p && (s+1)*(s+1)>1000000L*p);
        if (p<=120) {
            lo120*=s*p*p-2500*p-s;
            den120*=s*p*p;
        }
        I d=I(s)*(p+1)*p*p*p*p;
        I b=I(2000)*(p*p+4)*p*p+4*s*(p+1);
        up*=d+b;
        lo*=d-b;
        den*=d;
    }
    check(100*lo120>43*den120);
    check(1000*up<1718*den && 1000*lo>553*den);
    std::cout<<"rational product inequalities 3, primes "<<count<<'\n';
}

constexpr R a=.32700077365160496L,b=.058522674844878955L,c=.47671165934373955L;
constexpr R det=a*c-b*b;
R norm(int x,int y,bool dual) {
    if (dual) return (c*x*x-2*b*x*y+a*y*y)/det;
    return a*x*x+2*b*x*y+c*y*y;
}
int res(int x,int n) { return (x%n+n)%n; }
std::vector<R> weights(int n,R t,bool dual) {
    // Lower bounds for the least eigenvalues from diagonal dominance.
    int cap=1+std::ceil(std::sqrt(80/(t*(dual?1.7L:.26L))));
    std::vector<R> v(n*n);
    for (int x=-cap;x<=cap;++x) for (int y=-cap;y<=cap;++y)
        v[n*res(x,n)+res(y,n)] += std::exp(-t*norm(x,y,dual));
    return v;
}
void poisson() {
    R error=0;
    int count=0;
    for (int n=1;n<=20;++n) for (R T : {.1L,1.L,5.L,20.L,100.L}) {
        auto p=weights(n,1/T,false);
        auto q=weights(n,pi*pi*T/(n*n),true);
        for (int j=1;j<=n;++j) {
            R direct=0,dual=0;
            for (int x=0;x<n;++x) for (int y=0;y<n;++y) {
                int i=n*x+y;
                direct+=p[i]*p[n*res(j*x,n)+res(j*y,n)];
                dual+=q[i]*q[n*res(-j*x,n)+res(-j*y,n)];
            }
            dual*=pi*pi*T*T/(n*n*det);
            error=std::max(error,std::abs(direct-dual)/direct);
            ++count;
        }
    }
    std::cout<<"Poisson comparisons "<<count<<", max relative difference "<<error<<'\n';
    check(error<1e-12L);
}

R model(int m) {
    // E is y^2 + y = x^3 + x^2 - 2x. Count points at each good prime.
    R v=1;
    for (int p=2;p<=m;++p) if (m%p==0) {
        if (p==2 || p==3 || p==389) return 0;
        int e=0;
        while (m%p==0) { ++e; m/=p; }
        if (e>2) return 0;
        int trace=p;
        std::vector<int> cnt(p);
        for (int y=0;y<p;++y) ++cnt[res(y*y+y,p)];
        for (int x=0;x<p;++x) trace-=cnt[res(x*x*x+x*x-2*x,p)];
        R L=R(p)/(p+1-trace), Lt=R(p)/(p+1+trace);
        R D=(1-1.L/p)*((L+Lt)/2+1.L/p);
        v*=e==1 ? (L-Lt)/(2*D) : (L+Lt)/(2*D)-1;
    }
    return v;
}

void profile() {
    R mu=norm(0,1,true);
    int count=0;
    for (R ratio : {.0001L,.001L,.01L,.1L,.5L,1.L}) {
        R profile=0, first=0;
        for (int m=1;m<=300;++m) {
            R t=pi*pi*ratio*(1+m*m);
            if (t*mu>120) break;
            int cap=1+std::ceil(std::sqrt(110/(t*1.7L)));
            R group=0;
            for (int x=-cap;x<=cap;++x) for (int y=-cap;y<=cap;++y)
                if (x || y) group+=std::exp(-t*norm(x,y,true));
            if (m==1) first=group;
            profile+=model(m)*group;
        }
        check(profile>first*(1-.68L*std::sqrt(2.L)));
        R relative=profile/(2*std::exp(-2*pi*pi*mu*ratio));
        if (ratio==1) check(std::abs(relative-1)<1e-6L);
        std::cout<<"ratio "<<ratio<<", profile "<<profile
                 <<", divided by shortest term "<<relative<<'\n';
        ++count;
    }
    check(count==6);
}
int main() {
    std::cout<<std::setprecision(12);
    products();
    poisson();
    profile();
}
