// Exact algebra checks for selmer-sign-trace.md.
// No numerical evaluation of L-functions, Selmer groups or the limiting sums.
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>

using Q = boost::multiprecision::cpp_rational;
void check(bool ok) {
    if (!ok) throw std::runtime_error("identity failed");
}

void local(int p, int a) {
    Q b = 1-Q(1,p), L = Q(p,p+1-a), Ltw = Q(p,p+1+a);
    Q K = (L+Ltw)/2, D = b*(K+Q(1,p));
    // Sum individual unit classes and the ramified class before normalization.
    std::array<Q,3> mass{b*Ltw/2, b/p, b*L/2};
    Q c0=0,c1=0,c2=0,g=0;
    for (int x=-1;x<=1;++x) {
        Q u = mass[x+1];
        c0 += u;
        c1 += u*x/b;
        c2 += u*(x*x/b-1);
        for (int y=-1;y<=1;++y) {
            Q pair = (1+Q(1,p))*(x*x*y*y-x*y)/(b*b);
            g += u*mass[y+1]*pair;
        }
    }
    check(c0==D && c1==K*Q(a,p+1) && c2==K-D);
    check(c0+c1+c2==L && g==K);
}

// One free coordinate and a cyclic torsion factor. Counts multiply on products.
void lattice(int n, int d, int l) {
    long count=0;
    for (int x=0;x<n;++x) for (int y=0;y<n;++y)
        for (int u=0;u<d;++u) for (int v=0;v<d;++v) {
            if ((x-l*y)%n) continue;
            for (int t=0;t<d;++t) if ((u-l*v-n*t)%d==0) {
                ++count;
                break;
            }
        }
    check(count*n*std::gcd(d,n)==n*n*d*d);
}

Q pos_power(Q t, int j) {
    if (t<=0) return 0;
    Q v=1;
    for (int i=1;i<=j;++i) v=v*t/i;
    return v;
}
Q box(int k, int j, Q t) {
    Q v=0, weight=Q(1,1<<k);
    for (int i=0;i<=k;++i) {
        v += weight*pos_power(2*k-2*i-t,k+j);
        weight = -weight*(k-i)/(i+1);
    }
    return v;
}
int main() {
    int locals=0, lattices=0, splines=0;
    for (int p=5;p<=257;++p) {
        bool prime=true;
        for (int i=2;i*i<=p;++i) if (p%i==0) prime=false;
        if (!prime) continue;
        for (int a=-p;a<=p;++a) if (a*a<=4*p) {
            local(p,a);
            ++locals;
        }
    }
    for (int n=1;n<=16;++n) for (int d=1;d<=12;++d)
        for (int l=0;l<n;++l) {
            lattice(n,d,l);
            ++lattices;
        }
    // Reflection turns the two truncated powers into a full moment.
    // Compute the full moments separately by multiplying exponential series.
    std::array<Q,6> moments{1};
    for (int k=1;k<=10;++k) {
        auto old=moments;
        for (int j=0;j<6;++j) {
            moments[j]=0;
            for (int i=0;i<=j;++i)
                moments[j]+=old[j-i]*pos_power(2,i+1)/2;
        }
        for (int s=0;s<=6*k;++s) for (int j=0;j<6;++j) {
            Q t(s,3), full=0, coef=1;
            for (int i=0;i<=j;++i) {
                full += coef*moments[j-i];
                coef = -coef*t/(i+1);
            }
            Q left=box(k,j,t), right=box(k,j,2*k-t);
            check(left>=0 && left+(j%2?-1:1)*right==full);
            ++splines;
        }
    }
    std::cout<<"local "<<locals<<", lattice "<<lattices
             <<", smoothing "<<splines<<"\n";
}
