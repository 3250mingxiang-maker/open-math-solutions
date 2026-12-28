// First experiment with a second current supported on adjacent 54-site patches.
// Build with compile2.cmd diamond. Costs are relative to 1381796.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <map>
#include <vector>
#include <immintrin.h>
#include <string>
using namespace std;
#ifdef NDEBUG
#error "assertions required"
#endif
using U=uint64_t;using I=int64_t;
constexpr int L=1381796, T=6750000-L, INF=1000000000;
constexpr U FULL=(U(1)<<54)-1;
int en[1<<24];
int perm[12][54];U s[7],rows[156],edge,M[6];
U LUT[12][6][512];
U transform(U w,int j){
    auto&a=LUT[j];return a[0][w&511]|a[1][w>>9&511]|a[2][w>>18&511]|
        a[3][w>>27&511]|a[4][w>>36&511]|a[5][w>>45];
}
U canon(U w){U a=w;for(int i=1;i<12;i++)a=min(a,transform(w,i));return a;}
template<int B>struct Dict{
    static constexpr int mask=(1<<B)-1;
    U key[mask+1]{};int val[mask+1]{};
    int find(U w)const{
        int i=int((w*0x9E3779B97F4A7C15ULL)>>(64-B));
        while(key[i]&&key[i]!=w)i=(i+1)&mask;return i;
    }
    void put(U w,int x){assert(w);int i=find(w);assert(!key[i]||val[i]==x);key[i]=w;val[i]=x;}
    int get(U w)const{return val[find(w)];}
};
Dict<19> prices;
int cost(U w){
    I c=-L;
    for(U a:s){int z=en[_pext_u64(w,a)];if(z==INF)return INF;c+=z;}
    for(int i=0;i<6;i++)c+=prices.get(transform(w,i)&edge);
    assert(0<=c&&c<INF);
    return int(c);
}
void readData(){
    ifstream f("stars.in");
    for(U&a:s){f>>a;assert(popcount(a)==24);}
    for(U&a:rows){f>>a;assert(0<a&&a<=FULL);}
    for(auto&p:perm)for(int&i:p){f>>i;assert(0<=i&&i<54);}
    assert(f);
    for(int j=0;j<12;j++)for(int k=0;k<6;k++)for(int z=1;z<512;z++)
        LUT[j][k][z]=LUT[j][k][z&(z-1)]|(1ULL<<perm[j][9*k+countr_zero(unsigned(z))]);
    ifstream r("physical.in");for(U&m:M){r>>m;assert(popcount(m)==42);}assert(r);
    FILE*ef=fopen("energy.bin","rb");assert(ef&&fread(en,4,1<<24,ef)==1<<24);fclose(ef);
    ifstream q("prices.in");int floor,n,h[42],v[42];q>>floor>>n>>edge;
    assert(floor==L&&n==20722&&edge==M[0]);
    for(int&i:h)q>>i;for(int&i:v)q>>i;
    auto sym=[](U w,const int*t){U z=0;while(w){int j=countr_zero(w);w&=w-1;z|=1ULL<<t[j];}return z;};
    for(int i=0;i<n;i++){
        U k;int p;q>>k>>p;assert(q&&k<(1ULL<<42)&&p&&abs(p)<=30000000);
        prices.put(_pdep_u64(k,edge),p);prices.put(_pdep_u64(sym(k,h),edge),-p);
        prices.put(_pdep_u64(sym(k,v),edge),p);prices.put(_pdep_u64(sym(sym(k,h),v),edge),-p);
    }
}
struct Arc{int f,t,e,k;U word;};
struct Region{U word;int e;vector<Arc> side[6];};
vector<Region> C;
unordered_map<U,int> idx;
map<pair<int,int>,int> vars;
vector<pair<int,int>> endpoints;
void readCenters(string path){
    ifstream A(path);U w;int u;
    while(A>>w>>u){
        int i=(int)C.size();assert(canon(w)==w&&!idx.count(w));
        for(int t=0;t<12;t++)idx[transform(w,t)]=i;
        assert(cost(w)==u-L);C.push_back({w,u-L});
    }
    assert(A.eof()&&!C.empty());
}
int var(int i,int j){
    if(i==j)return 0;
    auto p=minmax(i,j);
    auto[it,added]=vars.emplace(p,(int)vars.size()+1);
    if(added)endpoints.push_back(p);
    return i<j?it->second:-it->second;
}
template<class Visit>void adjacent(U root,int d,Visit a){
    U fit=M[(d+3)%6],freebits=FULL^fit;
    U w=_pdep_u64(_pext_u64(root,M[d]),fit);
    U need[156];int n=0;for(U r:rows)if(!(r&w))need[n++]=r;
    // Store the variable parts of the overlaps with the preceding and following satellites.
    U prev=M[(d+4)%6]&freebits,next=M[(d+2)%6]&freebits;
    assert(popcount(prev)==5&&popcount(next)==5);
    for(unsigned v=0;v<4096;v++){
        U y=w|_pdep_u64(v,freebits);bool good=true;
        for(int t=0;t<n;t++)if(!(y&need[t])){good=false;break;}
        if(!good)continue;
        int e=cost(y);assert(e!=INF);
        a(y,e,int(_pext_u64(y,prev)),int(_pext_u64(y,next)));
    }
}
constexpr int NOTCORE=2000000000;
void build(){
    I all=0,nEdges=0,inn=0;int N=(int)C.size();
    for(int i=0;i<N;i++){
        auto& c=C[i];
        for(int j=0;j<6;j++){
            Arc best[1024];for(auto&b:best)b.e=INF;
            adjacent(c.word,j,[&](U w,int e,int f,int t){
                ++all;auto p=idx.find(w);
                if(p==idx.end()){
                    auto&b=best[32*f+t];if(b.e>e)b={f,t,e,int(NOTCORE),w};
                }else{
                    auto z=var(i,p->second);c.side[j].push_back({f,t,e,z,w});++inn;
                }
            });
            for(auto b:best)if(b.e<INF)c.side[j].push_back(b);
            nEdges+=c.side[j].size();
        }
    }
    cerr<<"centers "<<N<<" arcs "<<all<<" collapsed "<<nEdges<<" inner "<<inn<<" vars "<<vars.size()<<endl;
}


constexpr I BIG=1LL<<55;
struct Choice{I score;const Arc *a;};
struct Result{I cost;const Arc *a[6];};
vector<I> P;
I delta;
I price(int k){return k==NOTCORE?delta:(k<0?-P[-k]:P[k]);}
Result separate(Region const& c,I limit){
    Result res{};res.cost=limit;
    static vector<Choice> candidates[6];
    I mn[6],sum=c.e;
    for(int i=0;i<6;i++){
        mn[i]=BIG;
        for(auto &a:c.side[i])mn[i]=min(mn[i],a.e+price(a.k));
        assert(mn[i]<BIG);
        sum+=mn[i];
    }
    if(sum>=limit)return res;
    int j0=0;
    for(int i=0;i<6;i++){
        auto& v=candidates[i];v.clear();
        for(auto &a:c.side[i]){
            I z=a.e+price(a.k)-mn[i];if(sum+z<limit)v.push_back({z,&a});
        }
        if(v.size()<candidates[j0].size())j0=i;
    }
    I best=limit-sum;
    for(auto [z,a]:candidates[j0])if(z<best){
        I dp[6][32];const Arc* back[6][32];
        fill_n(dp[0],32,BIG);dp[0][a->t]=z;
        for(int k=1;k<6;k++){
            int j=(j0+k)%6;
            fill_n(dp[k],32,BIG);
            for(auto [y,u]:candidates[j]){
                I v=dp[k-1][u->f]+y;
                if(v<dp[k][u->t]){dp[k][u->t]=v;back[k][u->t]=u;}
            }
        }
        int r=a->f;
        if(dp[5][r]<best){
            best=dp[5][r];res.cost=best+sum;res.a[j0]=a;
            for(int k=5;k>=1;k--){auto u=back[k][r];res.a[(j0+k)%6]=u;r=u->f;}
            assert(r==a->t);
            if(!best)break;
        }
    }
    return res;
}
void outputEdges(){
    ofstream f("edges2.txt");
    for(auto [i,j]:endpoints)f<<C[i].word<<" "<<C[j].word<<"\n";
}
void serve(){
    cout<<C.size()<<" "<<endpoints.size()<<endl;
    I lim;
    while(cin>>lim>>delta){
        P.assign(endpoints.size()+1,0);for(int j=1;j<(int)P.size();j++){cin>>P[j];assert(cin&&abs(P[j])<1000000000);}
        for(int i=0;i<(int)C.size();i++){
            auto &c=C[i];
            Result r=separate(c,lim);
            if(r.cost>=lim)continue;
            I base=c.e;for(auto a:r.a)base+=a->e;
            cout<<i<<" "<<r.cost<<" "<<base;
            for(auto a:r.a)cout<<" "<<a->k;
            for(auto a:r.a)cout<<" "<<canon(a->word);
            cout<<"\n";
        }
        cout<<"end"<<endl;
    }
}
void cache(bool save){
    FILE*f=fopen("diamond.tmp",save?"wb":"rb");assert(f);
    auto data=[&](void *p,size_t n){if(!n)return;if(save){assert(fwrite(p,1,n,f)==n);}else{assert(fread(p,1,n,f)==n);}};
    auto savevec=[&](auto&v){size_t n=v.size();data(&n,sizeof n);if(!save)v.resize(n);data(v.data(),n*sizeof(v[0]));};
    size_t n=C.size();data(&n,sizeof n);if(!save)C.resize(n);
    for(auto &c:C){data(&c.word,8);data(&c.e,4);for(auto&v:c.side)savevec(v);}
    savevec(endpoints);fclose(f);
}
#ifndef LIFT_LIBRARY
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc>1){readData();readCenters(argv[1]);build();cache(true);}else{readData();cache(false);}
    outputEdges();serve();
}


#endif
