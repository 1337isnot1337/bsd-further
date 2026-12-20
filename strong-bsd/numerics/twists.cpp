// Positive fundamental discriminants n = 1 mod 24N. Use twist root sign of E.
// ./twists < jobs.txt > afe.txt ; jobs columns: curve, N, first zero (ignored)
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <vector>
#include <set>
using namespace std;
using R=long double;
constexpr R pi=3.141592653589793238462643383279502884L;
vector<int> prime_factors(int n) {
    vector<int> F;
    for(int p=2;p*p<=n;p++) if(n%p==0){
        F.push_back(p); n/=p;
        if(n%p==0) return {};
    }
    if(n>1) F.push_back(n);
    return F;
}
vector<int8_t> character(int n) {
    vector<int8_t> chi(n,1);
    for(int p:prime_factors(n)) {
        vector<int8_t> leg(p,-1); leg[0]=0;
        for(int64_t j=1;j<p;++j) leg[j*j%p]=1;
        for(int j=0;j<n;++j) chi[j]*=leg[j%p];
    }
    return chi;
}
vector<int> coefficients(string label,int N,int M) {
    ifstream input(label+".bin",ios::binary), more("extra.bin",ios::binary);
    vector<int> a(M+1); a[1]=1;
    vector<bool> composite(M+1);
    for(int p=2;p<=M;p++) if(!composite[p]){
        auto& f=(p<=10000000)?input:more;
        assert(p<=10000000 || label=="5077a1");
        int16_t trace;
        f.read((char*)&trace,sizeof trace);
        assert(f && trace*trace<=4*p);
        a[p]=trace;
        for(int j=2,m=2*p;m<=M;m+=p,++j) {
            composite[m]=true;
            int64_t b=int64_t(trace)*a[j];
            if(j%p==0 && N%p) b-=int64_t(p)*a[j/p];
            assert(abs(b)<=2*m);
            a[m]=b;
        }
    }
    return a;
}
R central(const vector<int>& a,int n,int N,bool odd,int cut) {
    auto chi=character(n);
    R h=2*pi/(n*sqrt(R(N)));
    int M=int(cut/h);
    assert(M<int(a.size()));
    R result=0,weight=0;
    if(odd) weight=-expint(-(M+1)*h);
    R right=exp(-(M+1)*h),half=exp(-h/2);
    for(int m=M;m>0;--m) {
        R left=exp(-m*h);
        if(!odd) weight=left;
        else if(m<=1500) weight=-expint(-m*h);
        else weight+=(left/m+4*left*half/(m+.5L)+right/(m+1))/6;
        result+=R(a[m])*chi[m%n]*weight/m;
        right=left;
    }
    return 2*result;
}
int main(){
    string label; int N; double unused;
    cout<<setprecision(18);
    while(cin>>label>>N>>unused) {
        bool odd=N==37 || N==5077;
        set<int> twists;
        for(R T:{.75L,.765L,.78L}){
            R X=exp(exp(3*T));
            for(int n=1+24*N;n<1.99L*X;n+=24*N)
                if(n>1.01L*X && !prime_factors(n).empty()) twists.insert(n);
        }
        if(N==5077) twists.insert(243697);
        int M=int(*twists.rbegin()*40.L*sqrt(R(N))/(2*pi))+2;
        auto a=coefficients(label,N,M);
        for(int n:twists){
            R x=central(a,n,N,odd,40);
            cout<<label<<" "<<n<<" "<<x<<" ";
            if(n==*twists.begin()) cout<<x-central(a,n,N,odd,32);
            else cout<<"NA";
            cout<<"\n";
        }
        cout.flush();
    }
}
