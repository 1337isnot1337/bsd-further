// Exact finite tests for ../notes/cassels-{signs,transfer}.md.
// Neither Galois cohomology nor elliptic curve computations are performed.
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using U=unsigned long long;
void check(bool good) {
    if (!good) throw runtime_error("identity failed");
}

// Encode matrices of GL_2(F_2) by images of the two basis vectors.
int act(int a,int x) {
    return ((x&1)?(a&3):0)^((x&2)?(a>>2):0);
}
int pair2(int x,int y) { return ((x&1)&(y>>1))^((y&1)&(x>>1)); }
struct Element {
    int a,x,y,z;
    bool operator==(const Element&) const = default;
    Element operator*(Element h) const {
        return {act(a,h.a&3)+4*act(a,h.a>>2), x^act(a,h.x), y^act(a,h.y),
                z^h.z^pair2(x,act(a,h.y))};
    }
    int shift() const {
        int value=-1;
        for (int t=0;t<4;++t) if ((act(a,t)^t)==x)
            for (int s=0;s<4;++s) if ((act(a,s)^s)==y) {
                int bit=z^pair2(t,y);
                check(value==-1 || value==bit);
                value=bit;
            }
        return value;
    }
};
void central() {
    vector<Element> group;
    for (int i=1;i<4;++i) for(int j=1;j<4;++j) if(i!=j)
        for (int x=0;x<4;++x) for (int y=0;y<4;++y)
            for (int z=0;z<2;++z) group.push_back({i+4*j,x,y,z});
    const Element id{9,0,0,0};
    int hits=0;
    for (auto h:group) {
        Element inv=id;
        for (auto g:group) if(h*g==id) inv=g;
        check(inv*h==id);
        for (auto g:group) {
            check((h*g*inv).shift()==g.shift());
            if (g.shift()>=0) ++hits;
            if (h.a==9 && g.a==9)
                check((h*g*inv).z==(g.z^pair2(h.x,g.y)^pair2(g.x,h.y)));
        }
    }
    cout<<"conjugations "<<group.size()*group.size()<<", admissible "<<hits<<"\n";
}

using Matrix=array<unsigned,6>;
int rank2(Matrix a,int m) {
    int r=0;
    for (int j=0;j<m;++j) {
        int p=r;
        while (p<m && !(a[p]>>j&1)) ++p;
        if(p==m) continue;
        swap(a[p],a[r]);
        for(int i=0;i<m;++i) if(i!=r && (a[i]>>j&1)) a[i]^=a[r];
        ++r;
    }
    return r;
}
void toggle(Matrix& a,int i,int j) { a[i]^=1u<<j; a[j]^=1u<<i; }
U power(int a) { return U(1)<<a; }
int choose2(int a) { return a*(a-1)/2; }
U gaussian(int a,int k) {
    if (k>a) return 0;
    U x=1,y=1;
    for(int i=0;i<k;++i) { x*=power(a)-power(i); y*=power(k)-power(i); }
    return x/y;
}
U sp(int a) {
    U x=1;
    for(int i=2;i<=a;i+=2) x*=power(i-1)*(power(i)-1);
    return x;
}
U nonsingular(int a) {
    U x=1;
    for(int i=0;i<a;++i) x*=power(a)-power(i);
    return x/sp(a);
}
U predicted(int m,int b,int k) {
    U total=0;
    for (int t=0;2*t<=k;++t) {
        int l=k-2*t;
        if (2*l+2*t>b) continue;
        U x=1,y=1;
        for (int i=0;i<l;++i) { x*=power(b-i)-power(i); y*=power(l)-power(i); }
        U count=(x/y)*sp(b-2*l)/(sp(2*t)*sp(b-2*l-2*t));
        int a=m-2*k+2*t;
        total+=count*power(choose2(m-k)-choose2(a))*nonsingular(a);
    }
    return total*power(k*(m-b));
}
void forms() {
    int inverse_checks=0,moment_checks=0;
    for (int m:{2,4,6}) {
        U hist[7][7]{};
        for (U bits=0;bits<power(choose2(m));++bits) {
            Matrix a{};
            int pos=0;
            for(int i=0;i<m;++i) for(int j=0;j<i;++j)
                if ((bits>>pos++)&1) toggle(a,i,j);
            if (rank2(a,m)<m) continue;
            Matrix inverse{};
            for(int i=0;i<m;++i) for(int j=0;j<i;++j) {
                auto test=a;
                toggle(test,i,j);
                if(rank2(test,m)<m) toggle(inverse,i,j);
            }
            for (int i=0;i<m;++i) {
                unsigned row=0;
                for(int j=0;j<m;++j) if(a[i]>>j&1) row^=inverse[j];
                check(row==power(i));
            }
            ++inverse_checks;
            for (int b=0;b<=m;b+=2) {
                ++hist[b][m-rank2(a,m)];
                if(b<m) toggle(a,b,b+1);
            }
        }
        for (int b=0;b<=m;b+=2) for(int k=0;k<=m;++k) {
            U moment=0;
            for(int j=k;j<=m;++j) moment+=hist[b][j]*gaussian(j,k);
            check(moment==predicted(m,b,k));
            ++moment_checks;
        }
        if (m==4) check(hist[2][2]*7==nonsingular(4)*4);
    }
    cout<<"inverse recoveries "<<inverse_checks<<", subspace moments "<<moment_checks<<"\n";
}
int main() { central(); forms(); }
