// Support of a few terms together with the total of a free set.
// Enumerate signed directions only up to coordinate automorphisms.
// All bounds are integer. Failure to find a proof is reported explicitly.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error "assertions required"
#endif
using namespace std;
using Byte=uint8_t;
using Wide=uint64_t;
constexpr int NMAX=600;
constexpr int AX=5;
using Row=array<Byte,NMAX>;
int N,terms,target,dimension,threshold;
vector<int> moduli,units,orbits;
int neg[NMAX],absdir[NMAX],orderBy[NMAX];
int16_t add[NMAX][NMAX],act[NMAX][NMAX];
int generator[NMAX],orbitSize[NMAX];
vector<int> seq;
int chosen[AX];
Row corr[AX+1];
long long leaves,large,generating,cores,strong,edges;

// Test generation by closing under the given axes.
bool spans(const int *basis,int width){
    bool present[NMAX]={true};
    int pts[NMAX]={0};
    int count=1;
    for(int j=0;j<width&&count<N;j++){
        int a=basis[j];
        if(present[a])continue;
        for(int k=0;k<count;k++){
            int y=add[pts[k]][a];
            if(!present[y]){
                present[y]=true;
                pts[count++]=y;
            }
        }
    }
    return count==N;
}
void setup(){
    vector<vector<int>> digits(N,vector<int>(moduli.size()));
    for(int x=0;x<N;x++){
        int t=x;
        bool unit=true;
        for(int j=int(moduli.size())-1;j>=0;j--){
            int u=t%moduli[j];
            t/=moduli[j];
            digits[x][j]=u;
            if(gcd(u,moduli[j])!=1)unit=false;
        }
        if(unit)units.push_back(x);
    }
    for(int x=0;x<N;x++)for(int y=0;y<N;y++){
        int s=0,t=0;
        for(size_t j=0;j<moduli.size();j++){
            int m=moduli[j],u=digits[x][j],v=digits[y][j];
            s=s*m+(u+v)%m;
            t=t*m+(u*v)%m;
        }
        add[x][y]=s;act[x][y]=t;
        if(s==0)neg[x]=y;
    }
    for(int x=0;x<N;x++){
        absdir[x]=min(x,neg[x]);
        assert(add[x][neg[x]]==0);
    }
    fill(begin(orbitSize),end(orbitSize),0);
    for(int x=1;x<N;x++)if(x==absdir[x]){
        int least=x;
        for(int u:units)least=min(least,absdir[act[u][x]]);
        generator[x]=least;
        ++orbitSize[least];
        seq.push_back(x);
    }
    sort(seq.begin(),seq.end(),[](int a,int b){
        int x=generator[a],y=generator[b];
        if(orbitSize[x]!=orbitSize[y])return orbitSize[x]>orbitSize[y];
        return x==y?a<b:x<y;
    });
    for(size_t j=0;j<seq.size();j++)orderBy[seq[j]]=j;
}

// Store three periods of each cyclic row. The multiplication by two
// and two additions inside one machine word never carry across bytes.
struct Count {
    Byte profile[3*NMAX+8];
    Wide tags[NMAX];
    int last,rows,stride,words;
    Wide bonus;
    void init(){
        last=moduli.back();rows=N/last;
        stride=last*3;words=(last+7)/8;
        bonus=(128-threshold)*0x0101010101010101ULL;
        for(int j=0;j<rows;j++)for(int u=0;u<words;u++){
            Byte mask[8]={};
            for(int k=0;k<8;k++){
                int idx=8*u+k,x=last*j+idx;
                if(idx<last && x!=neg[x])mask[k]=128;
            }
            memcpy(tags+j*words+u,mask,8);
        }
    }
    void load(const Row& r){
        for(int j=0;j<rows;j++)for(int k=0;k<3;k++)
            memcpy(profile+stride*j+last*k,r.data()+last*j,last);
    }
    static inline Wide group8(const Byte *u){
        Wide x;
        memcpy(&x,u,sizeof x);
        return x;
    }
    bool many(int w){
        int n=0;
        for(int j=0;j<rows;j++){
            int a=add[w][j*last],b=add[neg[w]][j*last];
            int r=a/last,t=b/last;
            const Byte *x=profile+j*stride;
            const Byte *y=profile+r*stride+(a-r*last);
            const Byte *z=profile+t*stride+(b-t*last);
            for(int k=0;k<words;k++){
                Wide v=2*group8(x+8*k)+group8(y+8*k)+group8(z+8*k)+bonus;
                n+=__builtin_popcountll(v&tags[j*words+k]);
            }
        }
        return n>=2*terms;
    }
} counter;

void grow(const Row& a,Row& b,int w){
    auto *p=add[w],*q=add[neg[w]];
    for(int j=0;j<N;j++)b[j]=2*a[j]+a[p[j]]+a[q[j]];
}

long long remaining;

bool all_bad(const Row& a,int sigma){
    // The axes other than sigma must be genuine non-involutory terms.
    bool active[NMAX]={};
    vector<int> options,base;
    for(int j=0;j<dimension;j++)if(j!=sigma){
        int x=chosen[j];
        if(x==neg[x])return false;
        base.push_back(x);
    }
    for(int x:seq)if(x!=neg[x]&&a[x]>=threshold){
        active[x]=true;
        options.push_back(x);
    }
    assert(int(options.size())>=terms);
    ++cores;
    // For any allowed additional direction, exchange it for one of
    // the non-special axes. Every independent exchange gives necessary
    // overlap constraints on all remaining candidates.
    int sz=options.size();
    vector<vector<Byte>> pair(sz,vector<Byte>(sz,1));
    for(int b=0;b<dimension-1;b++){
        Row v{},aux{};
        v[0]=1;
        grow(v,aux,chosen[sigma]);v=aux;
        for(int j=0;j<dimension-1;j++)if(j!=b){
            grow(v,aux,base[j]);v=aux;
        }
        for(int j=0;j<sz;j++){
            int y=options[j];
            if(v[y])continue;
            for(int l=0;l<sz;l++){
                int z=options[l];
                if(2*v[z]+v[add[y][z]]+v[add[neg[y]][z]]<threshold)
                    pair[j][l]=pair[l][j]=0;
            }
        }
    }
    int left=sz,prior;
    do{
        prior=left;
        for(int j=0;j<sz;j++){
            int x=options[j];
            if(!active[x])continue;
            int count=0;
            for(int l=0;l<sz;l++)count+=active[options[l]]&&pair[j][l];
            if(count<terms){
                active[x]=false;
                if(--left<terms)return false;
            }
        }
    }while(prior!=left);
    ++strong;
    for(int x:base)if(!active[x])return false;
    ++remaining;
    printf("Survivor sigma=%d chosen",chosen[sigma]);
    for(int j=0;j<dimension;j++)printf(" %d",chosen[j]);
    printf(" remaining %d of %d\n",left,sz);
    return true;
}

bool run(int at,int first,const vector<int>& stabilizer,int involutions){
    Row& a=corr[at];Row& b=corr[at+1];
    if(at+1==dimension)counter.load(a);
    int end=int(seq.size())-(dimension-at)+1;
    for(int j=first;j<end;j++){
        int x=seq[j];
        if(a[x])continue;
        int inv=involutions+(neg[x]==x);
        if(inv>1)continue;
        bool minimal=true;
        if(stabilizer.size()>2)for(int u:stabilizer)
            if(absdir[act[u][x]]<x){minimal=false;break;}
        if(!minimal)continue;
        chosen[at]=x;
        if(at+1==dimension){
            ++leaves;
            if(!counter.many(x))continue;
            ++large;
            if(!spans(chosen,dimension))continue;
            ++generating;
            grow(a,b,x);
            for(int j=0;j<dimension;j++)
                if(all_bad(b,j))return false;
        }else{
            vector<int> next;
            if(stabilizer.size()>2){
                for(int u:stabilizer)if(absdir[act[u][x]]==x)next.push_back(u);
            }else next=stabilizer;
            grow(a,b,x);
            if(!run(at+1,j+1,next,inv))return false;
        }
    }
    return true;
}

long long starts,badtriples;

bool maybe_clique(uint32_t neighbors[],uint32_t avail,int need){
    if(need<=1)return avail!=0;
    while(__builtin_popcount(avail)>=need){
        int j=__builtin_ctz(avail);
        avail&=avail-1;
        if(maybe_clique(neighbors,avail&neighbors[j],need-1))return true;
    }
    return false;
}
// A triple corresponds to an 8-element support. If it cannot be
// extended by two further directions, all directions outside its
// difference set must form a clique in the sum/difference graph.
bool lacks_proof(const Row& f){
    int delta[27],nd=0,inside=0;
    for(int j=1;j<N;j++)if(f[j]){
        delta[nd++]=j;
        if(j<neg[j])inside++;
    }
    assert(nd<=26);
    int need=terms-inside;
    if(need>nd+1)return false;
    ++starts;
    int color[NMAX]={};
    int total=0;
    for(int x=1;x<N;x++)if(x<neg[x]&&!f[x]){
        int mask=0;
        for(int j=0;j<nd;j++)mask|=color[absdir[add[x][delta[j]]]];
        int k=__builtin_ctz(~unsigned(mask));
        if(k+1>=need){total=need;break;}
        color[x]=1<<k;
    }
    if(!total)return false;
    for(int x=1;x<N;x++)if(x<neg[x]&&!f[x]){
        int w[27],count=0;
        for(int j=0;j<nd;j++){
            int y=absdir[add[x][delta[j]]];
            if(y>x && y<neg[y] && !f[y])w[count++]=y;
        }
        if(count+1<need)continue;
        sort(w,w+count);
        count=int(unique(w,w+count)-w);
        if(count+1<need)continue;
        uint32_t graph[27]{};
        for(int j=0;j<count;j++)for(int k=j+1;k<count;k++){
            if(f[add[w[j]][w[k]]] || f[add[neg[w[j]]][w[k]]]){
                graph[j]|=uint32_t(1)<<k;
            }
        }
        if(!maybe_clique(graph,(uint32_t(1)<<count)-1,need-1))continue;
        chosen[3]=x;
        if(spans(chosen,4))return true;
    }
    return false;
}

vector<pair<int,int>> marked[NMAX];
void mark_triple(int inv){
    for(int j=0;j<3;j++){
        int sigma=chosen[j];
        if(inv && sigma!=neg[sigma])continue;
        int u0=chosen[(j+1)%3],v0=chosen[(j+2)%3];
        for(int t:units){
            if(absdir[act[t][sigma]]!=generator[sigma])continue;
            int a=absdir[act[t][u0]],b=absdir[act[t][v0]];
            marked[generator[sigma]].push_back({a,b});
        }
    }
}
int color_external(int sigma){
    static Byte adj[NMAX][NMAX]{};
    int degree[NMAX]={};
    bool active[NMAX]={};
    vector<int> list;
    for(int x:seq)if(x<neg[x]&&x!=sigma){
        list.push_back(x);active[x]=true;
    }
    for(int x:list)for(int y:list){
        adj[x][y]=absdir[add[x][y]]==sigma || absdir[add[x][neg[y]]]==sigma;
    }
    for(auto [x,y]:marked[sigma])adj[x][y]=adj[y][x]=1;
    for(int x:list){
        adj[x][x]=0;
        for(int y:list)degree[x]+=adj[x][y];
    }
    int left=list.size(),prev;
    do{
        prev=left;
        for(int x:list)if(active[x]&&degree[x]<terms-2){
            active[x]=false;--left;
            for(int y:list)degree[y]-=adj[x][y];
        }
    }while(prev!=left);
    if(left<terms-1)return left;
    sort(list.begin(),list.end(),[&](int x,int y){
        return degree[x]!=degree[y]?degree[x]>degree[y]:x<y;
    });
    auto colors=[&](int index){
        int used=0,color[NMAX]={};
        for(int x:list)if(active[x] && (!index || x%index)){
            bool no[NMAX]={};
            for(int y:list)if(adj[x][y])no[color[y]]=true;
            int j=1;
            while(no[j])j++;
            used=max(used,j);
            color[x]=j;
        }
        return used;
    };
    int cap=colors(0);
    // A free set in any subgroup of order <=128 has at most 16
    // members by the earlier kernel verification. The multiples of
    // index in the last coordinate form just such a subgroup.
    for(int index=2;cap>=terms-1 && index<=moduli.back();index++)
        if(moduli.back()%index==0 && N/index<=128)
            cap=min(cap,16+colors(index));
    return cap;
}

bool triples(int at,int first,const vector<int>& stab,int inv){
    Row& a=corr[at];Row& b=corr[at+1];
    for(int j=first;j+2-at<int(seq.size());j++){
        int x=seq[j];
        if(a[x] || (inv && neg[x]==x))continue;
        bool low=true;
        for(int u:stab)if(absdir[act[u][x]]<x){low=false;break;}
        if(!low)continue;
        chosen[at]=x;
        grow(a,b,x);
        int count=inv+(x==neg[x]);
        if(at==2){
            ++leaves;
            if(!lacks_proof(b))continue;
            ++badtriples;
            mark_triple(count);
        }else{
            vector<int> next;
            for(int u:stab)if(absdir[act[u][x]]==x)next.push_back(u);
            triples(at+1,j+1,next,count);
        }
    }
    if(at!=0)return true;
    int cap=0;
    for(int j=1;j<N;j++)if(j==generator[j])cap=max(cap,color_external(j));
    large=starts;generating=badtriples;cores=cap;strong=terms-1;
    return strong>cap;
}

int main(int ac,char** av){
    assert(ac>=5);
    dimension=atoi(av[1]);terms=atoi(av[2]);target=atoi(av[3]);
    threshold=(2<<dimension)+1-target;
    assert((dimension==4&&target==32)||(dimension==5&&target>=49&&target<=64));
    assert(terms>=26&&terms<=40&&threshold>=1&&threshold<=1<<dimension);
    N=1;
    for(int j=4;j<ac;j++){
        int x=atoi(av[j]);
        assert(x>=2&&x<=NMAX/N);
        moduli.push_back(x);N*=x;
    }
    setup();counter.init();
    corr[0][0]=1;
    bool valid=dimension==4?triples(0,0,units,0):run(0,0,units,0);
    printf("%s %lld %lld %lld %lld %lld %lld\n",valid?"verified":"incomplete",
           leaves,large,generating,cores,strong,remaining);
    return valid?0:1;
}
