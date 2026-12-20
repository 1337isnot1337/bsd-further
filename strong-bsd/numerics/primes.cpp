// Build with g++ -O2 -std=c++17 primes.cpp -o primes
// Pipe label, N, first ordinate to ./primes, one curve per line.
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using Real=long double;
constexpr uint32_t limit=10000000;

Real tail(Real v) {
    Real x=(v-1.01L)/.98L;
    if (x<.001L) return 1;
    if (x>.999L) return 0;
    return 1/(1+exp(1/(1-x)-1/x));
}
struct Power { Real y, b; };
struct Mean {
    Real T, local=0, forced=0, D=0, dD=0, dforced=0, P=0;
    void prime(int p, int ap, int n, Real y) {
        bool bad=(n%p==0);
        Real q=1.L/p, h=tail(y/T), f=(6*n%p==0)?1:h;
        Real z=log1p(((int)!bad-ap)*q);
        local-=h*z;
        forced-=f*z;
        dforced-=f*y*(ap-2*(int)!bad)/(p+(int)!bad-ap);
        if(bad) return;
        Real lambda2=ap*ap*q, den=(1+q)*(1+q)-lambda2*q;
        Real even=(1+q)/den, den1=2*(1+q)-lambda2;
        Real de=-2*y*q*(1-even*den1)/den;
        // log D - log S plus the removal at forced primes
        D+=2*log1p(-q)+log1p(q*(1+den))-f*log((1-q)*(even+q));
        dD+=(1-f)*de/(even+q)+2*y*q*(1/(1-q)-den1/den);
    }
};
struct Riesz {
    Real L, W=0, F=0, heat=0, s, edge;
    Riesz(Real l, Real u):L(l),s(l/(2*u)),edge(erfc(L/(2*sqrt(s)))){}
    void add(Real y,Real b) {
        Real t=1-y/L;
        W+=b*t*t;
        F-=y*b*(L-y);
        heat+=b*(erfc(y/(2*sqrt(s)))-(y/L)*edge);
    }
};
int main() {
    ifstream fp("primes.bin",ios::binary);
    vector<uint32_t> primes;
    uint32_t p;
    while(fp.read((char*)&p,sizeof p)) primes.push_back(p);
    assert(primes.size()==664579 && primes.back()==9999991);
    string label; int n; Real u;
    cout<<setprecision(20);
    while(cin>>label>>n>>u) {
        ifstream a(label+".bin",ios::binary);
        vector<Power> powers;
        vector<Mean> M={{2},{4},{6},{8}};
        vector<Riesz> R;
        for(Real L:{2.L,4.L,6.L,8.L,10.L,12.L,14.L,log(1e7L)}) R.emplace_back(L,u);
        for(int p:primes) {
            int16_t ap;
            a.read((char*)&ap,sizeof ap); assert(a && ap*ap<=4*p);
            Real y=log((Real)p);
            for(auto& m:M) m.prime(p,ap,n,y);
            Real prev=2,cur=ap;
            int64_t q=p;
            for(int j=1;q<=limit;++j,q*=p) {
                powers.push_back({j*y,cur/(j*q)});
                Real next=ap*cur-(n%p?p*prev:0);
                prev=cur;cur=next;
            }
        }
        sort(powers.begin(),powers.end(),[](auto x,auto y){return x.y<y.y;});
        Real prev=log(2.L),I=0,A=0,B=0;
        auto integrate=[&](Real x){ return -2*(x-prev)/(x*prev)*(A-(x+prev)/(2*x*prev)*B); };
        size_t i=0;
        for(auto& r:R) {
            while(i<powers.size() && powers[i].y<r.L) {
                auto [y,b]=powers[i++];
                I+=integrate(y);
                prev=y; A+=y*b; B+=y*y*b;
                for(auto& v:R) if(y<v.L) v.add(y,b);
                for(auto& m:M) m.P+=tail(y/m.T)*b;
            }
            cout<<"R "<<label<<" "<<r.L<<" "<<r.W<<" "<<2*r.F/(r.L*r.L)<<" "<<I+integrate(r.L)<<" "<<r.s<<" "<<r.heat<<" "<<r.W+I+integrate(r.L)<<"\n";
        }
        for(auto m:M) cout<<"V "<<label<<" "<<m.T<<" "<<m.local<<" "<<m.forced<<" "<<m.D<<" "<<m.dD<<" "<<m.dforced<<" "<<m.P<<"\n";
        cout.flush();
    }
}
