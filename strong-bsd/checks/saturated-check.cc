// C++20. Fixed cubic y^2=x^3-25x, B=4O, C=8O, L=12O.
// Coordinates indexed by pole orders 0,2,3,...,12. Slot 1 unused.
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using Z = boost::multiprecision::cpp_int;
template<class T> using Vec = array<T,13>;
constexpr int order(int i) {return i ? i+1 : 0;}
template<class T> T entry(const Vec<T>& z,int i,int j) {
    int a=order(i), b=order(j);
    if ((a&b&1)==0) return z[a+b];
    return z[a+b]-25*z[a+b-4];
}
Z content(const Vec<Z>& v) {
    Z d=0;
    for (auto& x:v) d=gcd(d,x);
    return d;
}
Z wedge(const Vec<Z>& v,const Vec<Z>& w) {
    Z g=0;
    for (int i=0;i<=12;i++)
        for (int j=0;j<i;j++) g=gcd(g,Z(v[i]*w[j]-v[j]*w[i]));
    return g;
}
Z minors(const Vec<Z>& v) {
    Z g=0, a[4][8];
    for (int i=0;i<4;i++)
        for (int j=0;j<8;j++) a[i][j]=entry(v,i,j);
    for (int i=0;i<4;i++) for (int k=0;k<i;k++)
        for (int j=0;j<8;j++) for (int h=0;h<j;h++)
            g=gcd(g,Z(a[i][j]*a[k][h]-a[i][h]*a[k][j]));
    return g;
}
Vec<Z> point(int a,int b,int d) {
    assert(b*b==a*a*a-25*a*d*d*d*d);
    Vec<Z> v{};
    for(int j=0;j<12;j++){
        int n=order(j);
        v[n]=pow(Z(d),12-n)*pow(Z(a),(n%2 ? n-3 : n)/2)*(n%2 ? b : 1);
    }
    assert(content(v)==1 && minors(v)==0);
    return v;
}
void pairs() {
    Vec<Z> infinity{}; infinity[12]=1;
    vector<Vec<Z>> pts{infinity};
    for(int d=1;d<=7;d++) for(int a=-80;a<=100;a++) if (gcd(a,d)==1){
        int n=a*a*a-25*a*d*d*d*d;
        if(n<0) continue;
        int b=int(sqrt(n));
        if(b*b==n){
            pts.push_back(point(a,b,d));
            if(b) pts.push_back(point(a,-b,d));
        }
    }
    int checked=0, bad2=0,bad5=0,alloc=0;
    for(size_t i=0;i<pts.size();i++) for(size_t j=0;j<i;j++){
        auto &u=pts[i], &v=pts[j];
        Z g=wedge(u,v);
        assert(g>0);
        bad2+=g%2==0; bad5+=g%5==0;
        auto test=[&](Z a,Z b){
            Vec<Z> y{};
            for(int k=0;k<=12;k++) y[k]=a*u[k]+b*v[k];
            Z c=content(y);
            for(auto& x:y) x/=c;
            assert(minors(y)*c*c==abs(a*b)*g*g);
            checked++;
            return c;
        };
        test(1,1); test(1,-1); test(6,35);
        for(int n: {18,128}){
            Z M=1;
            for(int k=2;k<=n;k++) M=lcm(M,Z(k));
            if (M%(g*g)!=0) continue;
            Z K=M/(g*g), tmp=K;
            vector<Z> powers;
            bool ok=true;
            for(int p=2;p<=n;p++) if(M%p==0){
                bool prime=true;
                for(int q=2;q*q<=p;q++) if(p%q==0) prime=false;
                if(!prime) continue;
                Z part=1;
                while(tmp%p==0){tmp/=p; part*=p;}
                if(part==1) ok=false;
                powers.push_back(part);
            }
            assert(tmp==1);
            if(!ok) continue;
            unsigned trials=n==18 ? 1u<<powers.size() : 3;
            for(unsigned s=0;s<trials;s++){
                Z a=1;
                for(unsigned h=0;h<powers.size();h++)
                    if(n==18 ? ((s>>h)&1) : (h%3==s)) a*=powers[h];
                assert(test(a,K/a)==1 && test(a,-K/a)==1);
                alloc+=2;
            }
        }
    }
    assert(bad2 && bad5 && alloc);
    cout<<pts.size()<<" endpoints, pairs coinciding mod 2 and mod 5 respectively "
        <<bad2<<" "<<bad5<<", gcd checks "<<checked<<", allocations incl signs "<<alloc<<"\n";
}
// Count solutions on the plane cubic by lifting, and independently
// lift all primitive vectors satisfying the matrix rank test for small p^e.
bool ranktest(const Vec<int>& v,int p,int q){
    int a[4][8],r=-1,s=-1;
    for(int i=0;i<4;i++) for(int j=0;j<8;j++){
        a[i][j]=entry(v,i,j)%q;
        if(a[i][j]%p) r=i,s=j;
    }
    if(r<0) return false;
    for(int i=0;i<4;i++) for(int j=0;j<8;j++)
        if((a[r][s]*a[i][j]-a[r][j]*a[i][s])%q) return false;
    return true;
}
void local(int p,int levels,int check){
    vector<pair<long long,long long>> affine{{0,0}};
    vector<Vec<int>> cone(1);
    long long q=1;
    cout<<"p="<<p<<" #W(Z/p^e), e=1.."<<levels;
    for(int e=1;e<=levels;e++){
        vector<pair<long long,long long>> next;
        for(auto [a,b]:affine) for(int i=0;i<p;i++) for(int j=0;j<p;j++){
            auto x=a+q*i,y=b+q*j;
            if((y*y-x*x*x+25*x)%(q*p)==0) next.emplace_back(x,y);
        }
        affine.swap(next);
        long long total=affine.size()+q;
        cout<<" "<<total;
        if(e<=check){
            vector<Vec<int>> nextcone;
            int bound=1;
            for(int j=0;j<12;j++) bound*=p;
            for(auto& v:cone) for(int n=0;n<bound;n++){
                Vec<int> z=v;
                for(int j=0,d=n;j<12;j++,d/=p) z[order(j)]+=q*(d%p);
                if(ranktest(z,p,q*p)) nextcone.push_back(z);
            }
            cone.swap(nextcone);
            assert((long long)cone.size()==total*q*(p-1));
        }
        if(e==levels && p!=2 && p!=5){
            int n=1;
            for(int a=0;a<p;a++) for(int b=0;b<p;b++) n+=(b*b-a*a*a+25*a)%p==0;
            assert(total==q*n);
        }
        q*=p;
    }
    cout<<", cone checked through e="<<check<<"\n";
}
int main(){
    pairs();
    local(2,12,4);
    local(3,6,2);
    local(5,6,0);
    local(7,5,0);
}
