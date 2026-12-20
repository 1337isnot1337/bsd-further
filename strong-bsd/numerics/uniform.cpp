// Compile with g++ -std=c++17 -O2 uniform.cpp -o uniform
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <cassert>
using namespace std;
using R=long double;
R power(R x,int n) {
    R y=1;
    while(n--) y*=x;
    return y;
}
R tail(int m,R y) {
    if(y<=m) return 1;
    if(y>=2*m) return 0;
    R sum=0,fact=1;
    for(int j=1;j<=m;j++) fact*=j;
    int bin=1;
    for(int k=0;k<2*m-y;++k){
        sum+=bin*power(2*m-y-k,m);
        bin=-bin*(m-k)/(k+1);
    }
    return sum/fact;
}
int main(){
    string label;int n;R unused;
    cout<<setprecision(19);
    while(cin>>label>>n>>unused){
        ifstream f(label+".bin",ios::binary),g("primes.bin",ios::binary);
        R P[9]={},L[9]={},heat[3]={};
        uint32_t p;
        while(g.read((char*)&p,sizeof p)){
            int16_t ap; f.read((char*)&ap,2); assert(f);
            R prev=2,cur=ap,lp=log(R(p));
            int64_t q=p;
            for(int j=1;q<=10000000;++j,q*=p) {
                R y=j*lp,b=cur/(j*q);
                for(int m:{4,6,8}){
                    R w=tail(m,y); P[m]+=w*b;
                    if(j==1) L[m]-=w*log1p(R((n%p!=0)-ap)/p);
                }
                int k=0;
                for(R s:{.5L,1.L,2.L}) heat[k++]+=b*erfc(y/(2*sqrt(s)));
                R next=ap*cur-(n%p?p*prev:0);
                prev=cur;cur=next;
            }
        }
        int k=0;
        for(int m:{4,6,8}) cout<<label<<" "<<m<<" "<<P[m]<<" "<<L[m]<<" "<<heat[k++]<<"\n";
    }
}
