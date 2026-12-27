// Exact small-group search, C++17 with 128-bit unsigned integers.
// Input (one group per invocation): cyclic factors in divisibility order.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using Bits = unsigned __int128;
constexpr int N = 128;
static int n = 1, m, rankG, mod[N], stride[N], rep[N], which[N];
static int freq[N+1], bestPair[N][N], parent[N*N];
static Bits later[N], ok[N], universe;
static int path[N], witness[N+1][N], want, upper, mode;
static unsigned long long tries, total;

static inline Bits bit(int i) { return Bits(1)<<i; }
static inline int weight(Bits a) {
    return __builtin_popcountll((unsigned long long)a) + __builtin_popcountll(a>>64);
}
static inline int first(Bits a) {
    if ((unsigned long long)a) return __builtin_ctzll((unsigned long long)a);
    return 64+__builtin_ctzll(a>>64);
}
static int digit(int x, int i) { return x/stride[i]%mod[i]; }
static int add(int x, int y) {
    int z=0;
    for (int i=0;i<rankG;i++) z+=(digit(x,i)+digit(y,i))%mod[i]*stride[i];
    return z;
}
static int neg(int x) {
    int z=0;
    for (int i=0;i<rankG;i++) z+=(mod[i]-digit(x,i))%mod[i]*stride[i];
    return z;
}
static int order(int x) {
    int t=1;
    for (int i=0;i<rankG;i++) t=lcm(t,mod[i]/gcd(digit(x,i),mod[i]));
    return t;
}
struct Rotation { Bits lo; int a,b; };
static Rotation rot[N][8];
static int nr[N];
static inline Bits turn(Bits x, const Rotation& r) {
    return ((x&r.lo)<<r.a) | ((x&~r.lo)>>r.b);
}
template<int R> static inline Bits moveBy(Bits x, int i) {
    if constexpr (R==1) return ((x<<rep[i])&universe) | (x>>(n-rep[i]));
    if constexpr (R==2) {
        if (nr[i]==1) return turn(x,rot[i][0]);
        return turn(turn(x,rot[i][0]),rot[i][1]);
    }
    for(int j=0;j<nr[i];j++) x=turn(x,rot[i][j]);
    return x;
}
static int root(int x) { return x==parent[x]?x:parent[x]=root(parent[x]); }
// Only use permutations induced by genuine automorphisms. Full generation is unnecessary.
template<class F> static void automorphism(F map) {
    int p[N];
    Bits seen=0;
    for(int x=0;x<m;x++){
        p[x]=which[map(rep[x])];
        assert(p[x]>=0 && p[x]<m && !(seen&bit(p[x])));
        seen|=bit(p[x]);
    }
    for(int i=0;i<m;i++) for(int j=i;j<m;j++){
        int a=root(N*i+j), b=root(N*min(p[i],p[j])+max(p[i],p[j]));
        parent[max(a,b)]=min(a,b);
    }
}
static void prepare() {
    universe=n==128?~Bits(0):bit(n)-1;
    vector<int> v;
    for(int x=1;x<n;x++) if(x<=neg(x)) v.push_back(x);
    sort(v.begin(),v.end(),[](int x,int y){
        int a=order(x),b=order(y);
        return a!=b?a>b:x<y;
    });
    m=(int)v.size();
    which[0]=-1;
    for(int i=0;i<m;i++) {
        rep[i]=v[i]; which[v[i]]=which[neg(v[i])]=i;
        for(int j=i+1;j<m;j++) later[i]|=bit(j);
        for(int j=0;j<rankG;j++) if(int t=digit(v[i],j)){
            auto &r=rot[i][nr[i]++];
            r.a=t*stride[j]; r.b=(mod[j]-t)*stride[j];
            for(int k=0;k<n;k++) if(digit(k,j)+t<mod[j]) r.lo|=bit(k);
        }
        for(int k=0;k<n;k++) assert(moveBy<0>(bit(k),i)==bit(add(k,v[i])));
    }
    iota(parent,parent+N*N,0);
    for(int i=0;i<rankG;i++) {
        for(int u=2;u<mod[i];u++) if(gcd(u,mod[i])==1)
            automorphism([=](int x){
                int a=digit(x,i); return x+(a*u%mod[i]-a)*stride[i];
            });
        for(int j=0;j<rankG;j++) if(i!=j){
            int s=mod[i]/gcd(mod[i],mod[j]); // shear i by a homomorphism from j
            automorphism([=](int x){
                int a=digit(x,i);return x+((a+s*digit(x,j))%mod[i]-a)*stride[i];
            });
        }
    }
    for(int i=0;i<m;i++) for(int j=i;j<m;j++) bestPair[i][j]=root(N*i+j);
}

// S = all subset sums including the empty sum, U = sums with one representation.
// A choice of signs can make the set zero-sum free iff U is nonempty.
// For any such signing, nonempty sums of the remaining suffix must avoid -S
// (up to the translation caused by signing). This gives the test against freq.
template<int R> static void dfs(int depth, Bits S, Bits U, Bits cand) {
    int left=want-depth;
    if(weight(cand)<left) return;
    while(cand) {
        int i=first(cand);
        cand &= cand-1;
        tries++;
        Bits t=moveBy<R>(S,i), s=S|t;
        int count=weight(s);
        if(count+freq[left-1]>upper) continue;
        Bits u=(U&~t)|(moveBy<R>(U,i)&~S);
        if(!u) continue;
        path[depth]=i;
        if(left==1) {
            upper=count-1; // best nonempty sum count, seek strictly better
            copy(path,path+want,witness[want]);
            if(mode==1) return;
        } else {
            dfs<R>(depth+1,s,u,cand&ok[i]);
            if(mode==1 && upper<n) return;
        }
    }
}

template<int R> static void runSearch() {
    for(int i=0;i<m;i++) {
        if(bestPair[i][i]!=N*i+i) continue;
        for(int j=i+1;j<m;j++) {
            int k=N*i+j;
            if(bestPair[i][j]!=k) continue;
            Bits cand=later[j];
            for(int x=j+1;x<m;x++) {
                if(bestPair[i][x]<k || bestPair[j][x]<k) cand &= ~bit(x);
            }
            if(weight(cand)<want-2) continue;
            for(Bits z=cand;z;z&=z-1) {
                int x=first(z);
                ok[x]=later[x];
                for(Bits w=cand&later[x];w;w&=w-1) {
                    int y=first(w);
                    if(bestPair[x][y]<k) ok[x]&=~bit(y);
                }
            }
            path[0]=i;path[1]=j;
            Bits s=1|bit(rep[i])|bit(rep[j])|bit(add(rep[i],rep[j]));
            assert(weight(s)==4);
            dfs<R>(2,s,s,cand);
            if(mode==1 && upper<n) return;
        }
    }
}
static int search(int k, bool decision){
    if(k==0) return 0;
    if(k>m) return n;
    if(k==1) {witness[1][0]=0;return 1;}
    if(k==2) {witness[2][0]=0;witness[2][1]=1;return 3;}
    mode=decision; want=k; upper=n; tries=0;
    if(rankG==1) runSearch<1>(); else if(rankG==2) runSearch<2>(); else runSearch<0>();
    total+=tries;
    return upper;
}
int main(int argc, char **argv) {
    for(int i=1;i<argc;i++) {
        int b=atoi(argv[i]);
        assert(b>=2 && b<=N/n && (!rankG || b%mod[rankG-1]==0));
        mod[rankG]=b;stride[rankG++]=n;n*=b;
    }
    prepare();
    int cap=1;
    while(cap*cap<2*n) cap++;
    int cutoff=(cap+1)/2+1;
    int d=0;
    vector<int> minima;
    for(int k=1;k<=m+1;k++){
        bool decision=k>cutoff;
        int a=search(k,decision);
        if(a==n) break;
        if(!decision) {freq[k]=a;minima.push_back(a);}
        else {
            // superadditivity of the nonempty support minimum
            for(int i=1;i<k;i++) freq[k]=max(freq[k],freq[i]+freq[k-i]);
        }
        d=k;
    }
    printf("{\"order\":%d,\"maximum\":%d,\"trials\":%llu,\"representatives\":[",n,d,total);
    for(int i=0;i<d;i++) printf("%s%d",i?",":"",rep[witness[d][i]]);
    printf("],\"min_nonempty\":[");
    for(int i=0;i<(int)minima.size();i++)printf("%s%d",i?",":"",minima[i]);
    printf("]}\n");
}
