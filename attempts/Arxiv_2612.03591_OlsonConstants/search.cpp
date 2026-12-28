// Exact decision search for signed subset-sum supports, 1 < |G| <= 512.
// Compile with g++ -std=c++20 -O3 [-march=native]. No floating point.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "assertions required"
#endif
#if defined(__AVX512VBMI2__) && defined(__AVX512BW__) && defined(__AVX512VPOPCNTDQ__) && defined(__AVX512VBMI__) && !defined(SCALAR)
#include <immintrin.h>
#define FAST 1
#endif
using namespace std;
constexpr int N = 512, K = 48;
using word = uint64_t;
using Mask = array<word,8>;
using Index = uint16_t;
static void setbit(Mask& m,int i){ m[i/64] |= word(1)<<(i%64); }
static bool has(const Mask& m,int i){ return (m[i/64]>>(i%64)) & 1; }
[[maybe_unused]] static int pop(const Mask& m){ int r=0;for(word w:m) r+=popcount(w);return r; }
static int n=1, q, h, num, goal, policy=0;
#ifdef FAST
static int width, pitch;
#endif
static vector<int> moduli, reps, f;
static int strides[12],inv[N],ord[N],cls[N],P[N*N],plusg[N][N],pos[N];
static unsigned long long steps[K+1],calls[K+1];
static int chosen[K+1],found,found_size;
static int need[K+1][N+1],cut[K+1];
static Mask good[N];
static vector<vector<int>> generators;

#ifdef FAST
using Vec=__m512i;
static inline Vec asvec(const Mask &m){return _mm512_loadu_si512(m.data());}
static inline Mask asmask(Vec m){Mask a;_mm512_storeu_si512(a.data(),m);return a;}
static inline int sizev(Vec v){return _mm512_reduce_add_epi32(_mm512_popcnt_epi64(v));}
static inline bool anyv(Vec v){return _mm512_test_epi64_mask(v,v)!=0;}
struct Shift {
    Vec lo,hi,sh,other,sh2;
    uint32_t mask;
};
static Vec full;
static Shift moveplan[N];
// Compact layout when round-the-row padding would need more than 512 bits.
// Each byte contains up to eight elements, one per block of 64 indices.
struct CompactShift { Vec source[8],bit[8]; };
static CompactShift compact[N];
static Vec compactMove(Vec x,int i){
    const auto &p=compact[i];
    Vec out=_mm512_setzero_si512();
    for(int j=0;64*j<n;j++){
        auto m=_mm512_test_epi8_mask(_mm512_permutexvar_epi8(p.source[j],x),p.bit[j]);
        out=_mm512_mask_add_epi8(out,m,out,_mm512_set1_epi8(1<<j));
    }
    return out;
}
static inline Vec movev(Vec x, int i){
    if(!width) return compactMove(x,i);
    const Shift& t=moveplan[i];
    if(width==8){
        Vec a=_mm512_permutexvar_epi8(t.lo,x);
        return ((_mm512_srlv_epi16(a,t.sh)&t.hi)|(_mm512_sllv_epi16(a,t.sh2)&t.other)) & full;
    }
    Vec a=_mm512_permutexvar_epi16(t.lo,x);
    if(q<=16) return (_mm512_srlv_epi16(a,t.sh)|_mm512_sllv_epi16(a,t.sh2)) & full;
    Vec b=_mm512_maskz_permutexvar_epi16(t.mask,t.hi,x);
    Vec c=_mm512_permutexvar_epi16(t.other,x);
    return (_mm512_shrdv_epi16(a,b,t.sh)|_mm512_sllv_epi16(c,t.sh2)) & full;
}
static inline Vec uniquev(Vec s, Vec u, Vec ts, int i){
    return (u & ~ts) | (movev(u,i) & ~s);
}
static void prepareShift(int i){
    auto &t=moveplan[i];
    int a=reps[i], back=inv[a];
    if(!width){
        for(int j=0;64*j<n;j++){
            uint8_t src[64]={},bit[64]={};
            for(int r=0;r<64&&64*j+r<n;r++){
                int k=plusg[64*j+r][back];
                src[r]=k%64;bit[r]=1<<(k/64);
            }
            compact[i].source[j]=_mm512_loadu_si512(src);
            compact[i].bit[j]=_mm512_loadu_si512(bit);
        }
        return;
    }
    int off=back%q;
    if(width==8){
        uint8_t bytes[64]={};
        for(int r=0;r<h;r++)bytes[r]=plusg[r*q][back]/q;
        t.lo=_mm512_loadu_si512(bytes);
        t.sh=_mm512_set1_epi16(off);
        t.sh2=_mm512_set1_epi16(q-off);
        t.hi=_mm512_set1_epi8((1<<(q-off))-1);
        t.other=_mm512_set1_epi8(((1<<off)-1)<<(q-off));
        return;
    }
    Index l[32]={},b[32]={},r[32]={},s[32]={},s2[32]={};
    int z=pitch/16;
    for(int row=0;row<h;row++){
        int src=plusg[row*q][back]/q;
        for(int j=0;j<z;j++){
            int k=row*z+j, start=(16*j+off)%q;
            l[k]=src*z+start/16;
            b[k]=l[k]+1;
            if(start/16+1<z) t.mask|=uint32_t(1)<<k;
            r[k]=src*z;
            s[k]=start%16;
            s2[k]=min(16,q-start);
        }
    }
    t.lo=_mm512_loadu_si512(l); t.hi=_mm512_loadu_si512(b);
    t.other=_mm512_loadu_si512(r); t.sh=_mm512_loadu_si512(s);t.sh2=_mm512_loadu_si512(s2);
}
#else
using Vec = Mask;
static Vec asvec(const Mask& m){return m;}
static Mask asmask(Vec m){return m;}
static int sizev(const Vec& v){return pop(v);}
static bool anyv(const Vec& v){for(auto a:v)if(a)return true;return false;}
static Vec operator|(const Vec& a,const Vec& b){Vec c;for(int j=0;j<8;j++)c[j]=a[j]|b[j];return c;}
static Vec movev(const Vec& v,int i){
    Vec out={};
    for(int k=0;k<n;k++)if(has(v,k)) setbit(out,plusg[k][reps[i]]);
    return out;
}
static Vec uniquev(const Vec& s,const Vec& u,const Vec& t,int i){
    Vec v=movev(u,i);
    for(int j=0;j<8;j++) v[j]=(u[j]&~t[j])|(v[j]&~s[j]);
    return v;
}
static void prepareShift(int){}
#endif
static Vec bitv(int x){Mask b={};setbit(b,pos[x]);return asvec(b);}
static int digit(int a,int j){return a/strides[j]%moduli[j];}
static int root(int i){
    while(P[i]!=i){P[i]=P[P[i]];i=P[i];}
    return i;
}
static int pairID(int i,int j){return min(i,j)*N+max(i,j);}
template<class F> static void applyAutomorphism(F map) {
    vector<int> perm(num);
    Mask seen={};
    for(int i=0;i<num;i++){
        int x=map(reps[i]);
        assert(x>0 && x<n);
        int u=cls[x];
        assert(u>=0 && u<num && !has(seen,u));
        setbit(seen,u);perm[i]=u;
    }
    if(policy>=3) generators.push_back(perm);
    for(int i=0;i<num;i++) for(int j=i;j<num;j++){
        int a=root(pairID(i,j)),b=root(pairID(perm[i],perm[j]));
        P[max(a,b)]=min(a,b);
    }
}
static uint32_t mix(uint32_t x){
    x^=x>>16;x*=0x7feb352dU;x^=x>>15;x*=0x846ca68bU;return x^(x>>16);
}
static void prepare(unsigned seed){
    q=moduli[0]; h=n/q;
    for(int j=0,z=1;j<(int)moduli.size();j++){strides[j]=z;z*=moduli[j];}
    for(int x=0;x<n;x++){
        for(int y=0;y<n;y++){
            int z=0;
            for(int j=0;j<(int)moduli.size();j++)
                z+=(digit(x,j)+digit(y,j))%moduli[j]*strides[j];
            plusg[x][y]=z;
            if(z==0)inv[x]=y;
        }
        int t=0,y=0; do {y=plusg[x][y];t++;} while(y);
        ord[x]=t;
        if(x && x<=inv[x]) reps.push_back(x);
    }
    sort(reps.begin(),reps.end(),[=](int x,int y){
        if(ord[x]!=ord[y])return ord[x]>ord[y];
        return seed ? mix(seed^x)<mix(seed^y) : x<y;
    });
    num=reps.size();
#ifdef FAST
    width=q<=8?8:16;
    pitch=(q+width-1)/width*width;
    if(pitch*h>N) width=0;
#ifdef FORCE_COMPACT
    width=0;
#endif
    Mask universe={};
    for(int x=0;x<n;x++){pos[x]=width ? x/q*pitch+x%q : x%64*8+x/64;setbit(universe,pos[x]);}
    full=asvec(universe);
#else
    iota(pos,pos+n,0);
#endif
    for(int i=0;i<num;i++){
        int a=reps[i];cls[a]=cls[inv[a]]=i;
        prepareShift(i);
        for(int j=0;j<n;j++) assert(asmask(movev(bitv(j),i))==asmask(bitv(plusg[j][a])));
    }
    // Subgroup of Aut(G) from coordinate units and elementary shears.
    iota(P,P+N*N,0);
    for(int j=0;j<(int)moduli.size();j++){
        int b=moduli[j];
        vector<int> basis={1};
        vector<bool> used(b);used[1]=true;
        for(int k=2;k<b;k++)if(gcd(k,b)==1&&!used[k]){
            applyAutomorphism([=](int x){int a=digit(x,j);return x+(a*k%b-a)*strides[j];});
            for(size_t l=0;l<basis.size();l++){
                int z=basis[l]*k%b;
                if(!used[z]){basis.push_back(z);used[z]=true;}
            }
        }
        for(int u=0;u<(int)moduli.size();u++)if(u!=j){
            int step=b/gcd(b,moduli[u]);
            applyAutomorphism([=](int x){
                int a=digit(x,j);
                return x+((a+step*digit(x,u))%b-a)*strides[j];
            });
        }
    }
    for(int i=0;i<num;i++)for(int j=i;j<num;j++)root(pairID(i,j));
    for(int r=0;r<=goal;r++){
        for(int s=0;s<=n;s++){
            need[r][s]=N+1;
            for(int j=r;j<=goal;j++)if(s<=f[j]-f[j-r]){
                need[r][s]=j-r;
                cut[r]=s;
                break;
            }
        }
    }
}
struct Item {Index x,c;};
static bool dfs(int r,Vec S,Vec U,const Index* list,int count,int required){
    if(count<required)return false;
    calls[r]++;
    const int next=r+1;
    const int lim=cut[next];
    Index available[N], pass[N];
    Item temp[N];
    int alive=0,stack=0;
    auto descend=[&](int i,int s,Vec all,Vec unique)->bool{
        int req=max(required-1,need[next][s]);
        if(alive>=req){
            chosen[r]=i;
            int number=0;
            for(int j=0;j<alive;j++) if(has(good[i],available[j]))pass[number++]=available[j];
            if(number>=req && dfs(next,all,unique,pass,number,req))return true;
        }
        available[alive++]=i;
        return false;
    };
    const bool order=policy && r>=4;
    // Any solution must use only individually viable extensions.
    for(int j=0;j<count;j++){
        if(alive+stack+count-j<required)break;
        int i=list[j];
        steps[next]++;
        auto T=movev(S,i), all=S|T;
        int s=sizev(all);
        if(s>lim) continue;
        auto unique=uniquev(S,U,T,i);
        if(!anyv(unique)) continue;
        if(s<=f[next]){
            chosen[r]=i;found=next;found_size=s;return true;
        }
        if(order) temp[stack++]={Index(i),Index(s)};
        else if(descend(i,s,all,unique))return true;
    }
    if(order && stack>=required){
        sort(temp,temp+stack,[=](Item a,Item b){return policy==1?a.c<b.c:a.c>b.c;});
        for(int j=0;j<stack;j++){
            auto [i,s]=temp[j];
            if(alive < max(required-1,need[next][s])){available[alive++]=i;continue;}
            auto t=movev(S,i);
            if(descend(i,s,S|t,uniquev(S,U,t,i))) return true;
        }
    }
    return false;
}
static bool solve(){
    for(int i=0;i<num;i++){
        if(root(pairID(i,i))!=pairID(i,i))continue;
        for(int j=i+1;j<num;j++){
            int d=pairID(i,j);
            if(root(d)!=d)continue;
            Index list[N];int l=0;
            for(int x=num-1;x>j;x--)
                if(root(pairID(i,x))>=d&&root(pairID(j,x))>=d)list[l++]=x;
            if(l<need[2][4])continue;
            for(int a=0;a<l;a++){
                int x=list[a]; good[x]={};
                for(int b=0;b<l;b++)if(a!=b&&root(pairID(x,list[b]))>=d)setbit(good[x],list[b]);
            }
            chosen[0]=i;chosen[1]=j;
            auto s=bitv(0)|bitv(reps[i])|bitv(reps[j])|bitv(plusg[reps[i]][reps[j]]);
            assert(sizev(s)==4);
            if(dfs(2,s,s,list,l,need[2][4]))return true;
        }
    }
    return false;
}
#include "rotation.hpp"
#include "frontier.hpp"

int main(int argc,char**argv){
    // Arguments: comma-separated lower profile (f(1),...,f(goal)), policy, seed, invariant factors.
    assert(argc>=5);
    istringstream ss(argv[1]);
    f.push_back(0);
    string tok;
    while(getline(ss,tok,','))f.push_back(stoi(tok));
    goal=f.size()-1;
    assert(goal>=3&&goal<=K&&f[1]==1&&f[2]==3);
    policy=stoi(argv[2]);unsigned seed=stoul(argv[3]);
    for(int j=argc-1;j>=4;j--){
        int b=stoi(argv[j]);assert(2<=b&&b<=N/n&&(moduli.empty()||moduli.back()%b==0));
        moduli.push_back(b);n*=b;
    }
    for(int a:f)assert(a>=0&&a<=n);
    assert(0<=policy&&policy<=6);
    bool ok;
    int selected=policy;
    if(policy>=5){
        int k=goal;
        assert(k>=10&&f[k]==n);
        int gap=7;
        switchDepth=8;
        int small=k-gap;
        assert(small>=3&&small<k);
        goal=small;
        policy=4;
        prepare(seed);
        ok=!rotateSolve(seed);
        unsigned long long basicTrials=0;
        for(int r=0;r<=goal;r++)basicTrials+=steps[r];
        cout<<"{\"base\":"<<basicTrials<<",";
        goal=k;
        policy=selected;
        if(ok)ok=!fixed(seed,small,selected==6);
    }else{
        prepare(seed);
        ok=policy>=3 ? !rotateSolve(seed) : !solve();
        cout<<"{";
    }
    cout<<"\"order\":"<<n<<",\"factors\":[";
    for(int j=argc-1;j>=4;j--)cout<<(j==argc-1?"":",")<<moduli[j-4];
    cout<<"],\"cycles\":"<<cycleCount<<",\"ok\":"<<(ok?"true":"false")<<",\"steps\":[";
    for(int i=0;i<=goal;i++)cout<<(i?",":"")<<steps[i];
    cout<<"],\"calls\":[";
    for(int i=0;i<=goal;i++)cout<<(i?",":"")<<calls[i];
    cout<<"],\"support\":"<<found_size<<",\"representatives\":[";
    for(int i=0;i<found;i++)cout<<(i?",":"")<<reps[chosen[i]];
    cout<<"]}\n";
}
