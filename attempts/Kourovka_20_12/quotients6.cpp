// Quotient obstruction in section 195. Independent of SAT, integer arithmetic only.
// Input: index, followed by two pairs of middle indices at each cut.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
using Z = std::int64_t;
using V = std::array<Z,5>;
using Grid = std::array<V,12>;
using Line = std::array<std::array<int,4>,3>;
struct Bound { Z order=1, prime=1; };
void ensure(bool b) { if (!b) throw std::runtime_error("certificate invariant"); }
Z magnitude(Z x) { return x<0 ? -x : x; }
Z largest_prime(Z n){
    Z p=1;
    for(Z i=2;i*i<=n;++i) while(n%i==0){p=i;n/=i;}
    return std::max(p,n);
}
V sub(V a,const V& b){for(int j=0;j<5;++j)a[j]-=b[j];return a;}
V add(V a,const V& b){for(int j=0;j<5;++j)a[j]+=b[j];return a;}
struct Hash {
    std::size_t operator()(Line const& a) const {
        std::size_t r=0;
        for(auto s:a)for(int x:s)r=131*r+x;
        return r;
    }
};
std::unordered_map<Line,Bound,Hash> memo;
std::array<Z,6> nodes{};
bool permitted(Line L,int k) {
    int n[3]{};
    for(int i=0;i<3;++i) {
        auto& a=L[i];
        for(int& x:a)x%=k;
        std::sort(a.begin(),a.end());
        n[i]=int(std::unique(a.begin(),a.end())-a.begin());
    }
    ensure(n[0]+n[1]+n[2]>3);  // The entries generate Z/k.
    unsigned char count[4096];
    std::fill(count,count+k,0);
    for(int i=0;i<n[0];++i)for(int j=0;j<n[1];++j)for(int l=0;l<n[2];++l)
        ++count[(L[0][i]+L[1][j]+L[2][l])%k];
    return std::find(count,count+k,1)==count+k;
}
Bound terminal(const Grid& p) {
    Line L{};
    int span=0;
    for(int i=0;i<3;++i){
        auto& a=L[i];
        for(int j=0;j<4;++j){
            Z v=p[4*i+j][0];ensure(magnitude(v)<1000000);a[j]=int(v);
        }
        std::sort(a.begin(),a.end());
        for(int j=3;j>=0;--j)a[j]-=a[0];
        span+=a[3];
    }
    ensure(0<span && span<=4096);
    std::sort(L.begin(),L.end());
    auto it=memo.find(L); if(it!=memo.end())return it->second;
    Bound out;
    for(int k=2;k<=span;++k)if(permitted(L,k)){
        out.order=k;out.prime=std::max(out.prime,largest_prime(k));
    }
    memo.emplace(L,out);
    return out;
}
// Apply unimodular coordinate operations simultaneously to the entire
// diagram and the chosen difference. Remove the coordinate it spans.
Grid project(Grid p, V d, int n, Z h){
    for(int j=1;j<n;++j){
        while(d[j]){
            Z q=d[0]/d[j];
            ensure(magnitude(q)<100000000);
            auto step=[&](V& v){
                ensure(magnitude(v[0])<100000000 && magnitude(v[j])<100000000);
                Z r=v[0]-q*v[j];
                v[0]=v[j];v[j]=r;
            };
            step(d);for(auto& v:p)step(v);
        }
    }
    ensure(magnitude(d[0])==h);
    for(auto& v:p){
        v[0]=v[n-1];v[n-1]=0;
        for(Z u:v)ensure(magnitude(u)<10000000);
    }
    return p;
}
Bound walk(const Grid& p,int n){
    ++nodes[n];
    if(n==1)return terminal(p);
    // The maximum in lexicographic order is the sum of the separate maxima.
    // A true equality leaves its fiber, or a proper smaller triple fails.
    V top{};
    for(int i=0;i<12;i+=4) top=add(top,*std::max_element(p.begin()+i,p.begin()+i+4));
    std::array<V,64> ds{};
    int m=0;
    for(int a=0;a<4;++a)for(int b=4;b<8;++b)for(int c=8;c<12;++c){
        V d=sub(top,add(p[a],add(p[b],p[c])));
        if(d!=V{})ds[m++]=d;
    }
    ensure(m>0);
    std::sort(ds.begin(),ds.begin()+m);
    Bound out;
    for(int i=0;i<m;++i){
        if(i && ds[i-1]==ds[i])continue;
        const V& d=ds[i];
        Z h=0;for(auto u:d)h=std::gcd(h,u);
        ensure(0<h && h<100000000);
        Bound next=walk(project(p,d,n,h),n-1);
        ensure(next.order<=100000000);
        out.order=std::max(out.order,h*next.order);
        out.prime=std::max({out.prime,largest_prime(h),next.prime});
    }
    return out;
}
int main(){
    int index;
    while(std::cin>>index) {
        Grid p{};
        for(int j=1;j<=3;++j)p[4+j][j-1]=1;
        p[2][3]=1;p[10][4]=1;
        for(int i:{0,2,8,10}){
            std::string s;ensure(bool(std::cin>>s));ensure(s.size()==2);
            int j=s[0]-'0',k=s[1]-'0';
            ensure(0<=j && j<4 && 0<=k && k<4 && j!=k);
            p[i+1]=add(p[i],sub(p[4+j],p[4+k]));
        }
        nodes.fill(0);
        Bound result=walk(p,5);
        std::cout<<"PASS "<<index<<" order "<<result.order<<" prime "<<result.prime<<" nodes";
        for(int i=5;i>0;--i)std::cout<<' '<<nodes[i];
        std::cout<<std::endl;
    }
    ensure(std::cin.eof());
}
