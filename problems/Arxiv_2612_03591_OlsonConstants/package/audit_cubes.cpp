// Independent verification of the initial-deletion lemma.
// First coordinate fastest. A direction is represented by the larger label.
// No input from the optimized verifier, its overlap code, or its counts.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "assertions required"
#endif
using namespace std;
namespace {
constexpr int maxN=560;
using Element=uint16_t;
using Perm=array<Element,maxN>;
using Flags=array<bool,maxN>;
using Shape=array<short,maxN>;
int n,m,b;
vector<int> factors,classes,ordinary;
int opposite[maxN],name_of[maxN],period[maxN];
Element plus_table[maxN][maxN],minus_table[maxN][maxN];
vector<Perm> units;
long long tested,irregular,filtered;
int parities;
vector<int> decode(int x) {
    vector<int> a;
    for(int f:factors){
        a.push_back(x%f);
        x/=f;
    }
    return a;
}
int encode(const vector<int>& a) {
    int y=0;
    for(int j=int(a.size());j-->0;)y=y*factors[j]+a[j]%factors[j];
    return y;
}
void initialize() {
    int vertices=0;
    for(int x=0;x<n;x++){
        vector<int> a=decode(x);
        assert(encode(a)==x);
        int t=1;
        for(int i=0;i<int(a.size());i++){
            int h=factors[i];
            t=lcm(t,h/gcd(h,a[i]));
            a[i]=h-a[i];
        }
        period[x]=t;
        opposite[x]=encode(a);
        name_of[x]=max(x,opposite[x]);
        if(t==2)++vertices;
        if(x && name_of[x]==x){
            classes.push_back(x);
            if(t!=2)ordinary.push_back(x);
        }
        for(int y=0;y<n;y++){
            vector<int> c=decode(x),d=decode(y);
            for(int k=0;k<int(c.size());k++)c[k]+=d[k];
            plus_table[x][y]=encode(c);
        }
    }
    parities=vertices;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        minus_table[i][j]=plus_table[i][opposite[j]];
        assert(plus_table[i][j]<n && (minus_table[i][j]==0)==(i==j));
    }
    set<Perm> distinct;
    for(int x=0;x<n;x++)if(period[x]==factors.back()){
        auto a=decode(x);
        bool ok=true;
        for(int k=0;k<int(a.size());k++)if(gcd(a[k],factors[k])!=1)ok=false;
        if(!ok)continue;
        Perm p{};
        for(int y:classes){
            auto c=decode(y);
            for(int k=0;k<int(a.size());k++)c[k]*=a[k];
            p[y]=name_of[encode(c)];
        }
        distinct.insert(p);
    }
    units.assign(distinct.begin(),distinct.end());
    assert(!units.empty());
    // Within an element order, compare the direction representatives.
    sort(classes.begin(),classes.end(),[](int x,int y){
        return make_pair(period[x],x)>make_pair(period[y],y);
    });
}
// Generation by reduction modulo the prime divisors, using row operations
// with no division. Any proper subgroup is contained in one of prime index.
bool generates(const vector<int>& list){
    int exponent=factors.back();
    for(int p=2;p<=exponent;p++){
        if(exponent%p)continue;
        while(exponent%p==0)exponent/=p;
        vector<vector<int>> rows;
        for(int j=0;j<int(factors.size());j++)if(factors[j]%p==0){
            vector<int> r;
            for(int x:list)r.push_back(decode(x)[j]%p);
            rows.push_back(r);
        }
        int rank=0;
        for(int i=0;i<int(list.size()) && rank<int(rows.size());i++){
            int pivot=rank;
            while(pivot<int(rows.size())&&!rows[pivot][i])pivot++;
            if(pivot==int(rows.size()))continue;
            swap(rows[rank],rows[pivot]);
            for(int l=rank+1;l<int(rows.size());l++){
                int u=rows[l][i],v=rows[rank][i];
                for(int t=i;t<int(list.size());t++)
                    rows[l][t]=(rows[l][t]*v+(p-rows[rank][t])*u)%p;
            }
            rank++;
        }
        if(rank!=int(rows.size()))return false;
    }
    return true;
}
// Construct all subset sums directly, so cross-checks also see actual sets.
vector<int> support(const vector<int>& axes){
    vector<int> s={0};
    Flags used{};
    used[0]=true;
    for(int x:axes){
        int before=s.size();
        for(int i=0;i<before;i++){
            int y=plus_table[s[i]][x];
            if(used[y])return {};
            used[y]=true;
            s.push_back(y);
        }
    }
    return s;
}
Shape differences(const vector<int>& s){
    Shape d{};
    for(int x:s)for(int y:s)++d[minus_table[x][y]];
    return d;
}
// Look for a clique of at least k vertices by deleting a vertex of minimum
// degree, considering both the clique through it and all other cliques.
bool room(vector<unsigned>& graph,unsigned pool,int k){
    if(k==1)return pool!=0;
    while(popcount(pool)>=k){
        int least=0,score=100;
        for(unsigned u=pool;u;u&=u-1){
            int i=countr_zero(u);
            int s=popcount(graph[i]&pool);
            if(s<score){least=i;score=s;}
        }
        pool^=1U<<least;
        if(score>=k-1 && room(graph,graph[least]&pool,k-1))return true;
    }
    return false;
}
bool suspect(int sigma,int a,int c){
    auto s=support({sigma,a,c});
    if(s.empty())return true;
    ++tested;
    Shape d=differences(s);
    vector<int> delta;
    int k=m;
    for(int x=1;x<n;x++)if(d[x]){
        delta.push_back(x);
        if(x>opposite[x])--k;
    }
    if(int(delta.size())<k-1)return false;
    // A global coloring of the graph on directions outside the difference
    // set. Use color 0 for unseen vertices and colors 1 through 27.
    unsigned assigned[maxN]={};
    int top=0;
    for(int x:ordinary)if(!d[x]){
        unsigned forbidden=1;
        for(int u:delta)forbidden|=assigned[name_of[minus_table[x][u]]];
        int first=countr_one(forbidden);
        assert(first>0 && first<=27);
        assigned[x]=1U<<first;
        top=max(top,first);
        if(top>=k)break;
    }
    if(top<k)return false;
    ++irregular;
    for(int x:ordinary)if(!d[x]){
        vector<int> nearby;
        for(int u:delta){
            int y=name_of[minus_table[x][u]];
            if(y<x && period[y]>2 && !d[y])nearby.push_back(y);
        }
        if(int(nearby.size())<k-1)continue;
        sort(nearby.begin(),nearby.end());
        nearby.erase(unique(nearby.begin(),nearby.end()),nearby.end());
        int width=nearby.size();
        if(width<k-1)continue;
        assert(width<=26);
        vector<unsigned> graph(width);
        for(int i=0;i<width;i++)for(int j=i+1;j<width;j++){
            int u=nearby[i],v=nearby[j];
            if(d[plus_table[u][v]]||d[minus_table[u][v]]){
                graph[i]|=1U<<j; graph[j]|=1U<<i;
            }
        }
        if(room(graph,(1U<<width)-1,k-1)&&generates({sigma,a,c,x})){
            ++filtered;
            return true;
        }
    }
    return false;
}
bool four(){
    // Choose the total first, then test unordered pairs of eligible terms.
    Flags total_seen{};
    for(int s:classes)if(!total_seen[s]){
        vector<const Perm*> stabilizer;
        for(auto& p:units){
            total_seen[p[s]]=true;
            if(p[s]==s)stabilizer.push_back(&p);
        }
        static int edge[maxN][maxN]{};
        for(int x:ordinary)for(int y:ordinary)edge[x][y]=-1;
        for(int x:ordinary)if(x!=s)for(int y:ordinary)if(y<x && y!=s && edge[x][y]==-1){
            int v=suspect(s,x,y);
            for(auto p:stabilizer){
                int a=(*p)[x],b=(*p)[y];
                edge[a][b]=edge[b][a]=v;
            }
        }
        vector<int> pool;
        for(int x:ordinary)if(x!=s)pool.push_back(x);
        for(;;){
            vector<int> next;
            for(int x:pool){
                int count=0;
                for(int y:pool)if(edge[x][y]==1)count++;
                if(count>=m-2)next.push_back(x);
            }
            if(pool.size()==next.size())break;
            pool.swap(next);
        }
        if(int(pool.size())<m-1)continue;
        // The intersection with any subgroup of order at most 128 has
        // at most 16 elements. Here we use preimages of divisors of the
        // exponent under the last-coordinate projection.
        bool done=false;
        for(int q=1;q<=factors.back();q++)if(factors.back()%q==0){
            if(q!=1 && n/q>128)continue;
            vector<vector<int>> independent;
            for(int x:pool){
                if(q!=1 && decode(x).back()%q==0)continue;
                int j=0;
                while(j<int(independent.size())&&
                      any_of(independent[j].begin(),independent[j].end(),
                             [&](int y){return edge[x][y]==1;}))j++;
                if(j==int(independent.size()))independent.push_back({});
                independent[j].push_back(x);
            }
            if(int(independent.size())+(q==1?0:16)<m-1){done=true;break;}
        }
        if(!done){
            cerr<<"unchecked graph "<<s<<' '<<pool.size()<<'\n';
            return false;
        }
    }
    return true;
}

// A generating cube with enough possible directions. Rebuild its support
// directly. For each possible special axis propagate incompatibilities
// from the supports of independent replacements.
bool blocked(const vector<int>& axes,int distinguished) {
    for(int i=0;i<5;i++)
        if(i!=distinguished && period[axes[i]]==2)return false;
    vector<int> pool;
    auto s=support(axes);
    assert(s.size()==32);
    auto r=differences(s);
    for(int v:ordinary)if(64-r[v]<b)pool.push_back(v);
    assert(int(pool.size())>=m);
    Flags impossible{};
    vector<Flags> forbid(pool.size());
    for(int i=0;i<int(pool.size());i++){
        for(int j=0;j<5;j++)if(j!=distinguished){
            auto next=axes; next[j]=pool[i];
            auto q=support(next);
            if(q.empty())continue;
            Flags present{};
            for(int u:q)present[u]=true;
            for(int k=0;k<int(pool.size());k++){
                int total=32;
                for(int u:q)total+=!present[plus_table[u][pool[k]]];
                if(total>=b)forbid[i][k]=forbid[k][i]=true;
            }
        }
    }
    int available=pool.size();
    for(;;){
        int before=available;
        for(int i=0;i<int(pool.size());i++)if(!impossible[pool[i]]){
            int needed=m;
            for(int j=0;j<int(pool.size());j++)
                if(!impossible[pool[j]]&&!forbid[i][j])--needed;
            if(needed>0){impossible[pool[i]]=true;--available;}
        }
        if(available<m)return false;
        if(available==before)break;
    }
    for(int j=0;j<5;j++)if(j!=distinguished){
        int x=axes[j];
        if(impossible[x]||find(pool.begin(),pool.end(),x)==pool.end())return false;
    }
    return true;
}

Element forward_move[maxN][maxN],backward_move[maxN][maxN];

bool last_axis(vector<int>& axes,const vector<const Perm*>& stabilizer,int first,int invol){
    auto q=support(axes);
    assert(q.size()==16);
    auto d=differences(q);
    // For each direction u count the pairs within the two halves and
    // those crossing from either half to the other. Work only with the
    // non-involutory representative of each sign class, in scalar lanes.
    int width=ordinary.size();
    int cost[maxN];
    for(int j=0;j<width;j++)cost[j]=65-b-2*d[ordinary[j]];
    for(int i=first;i<int(classes.size());i++){
        int x=classes[i];
        if(d[x]||(period[x]==2 && invol))continue;
        if(stabilizer.size()>1 && any_of(stabilizer.begin(),stabilizer.end(),
           [&](const Perm* p){return (*p)[x]>x;}))continue;
        ++tested;
        int count=0;
        for(int j=0;j<width;j++){
            if(d[forward_move[x][j]]+d[backward_move[x][j]]>=cost[j])count++;
        }
        if(count<m)continue;
        ++irregular;
        axes.push_back(x);
        if(generates(axes)){
            ++filtered;
            for(int special=0;special<5;special++)if(blocked(axes,special))return false;
        }
        axes.pop_back();
    }
    return true;
}

bool choose(vector<int>& axes,const vector<const Perm*>& stable,int first,int invol){
    if(axes.size()==4)return last_axis(axes,stable,first,invol);
    bool seen[maxN]={};
    for(int j=first;j+5-int(axes.size())<=int(classes.size());j++){
        int x=classes[j];
        if(seen[x]||(invol && period[x]==2))continue;
        // At the current prefix, two siblings related by a map fixing the
        // prefix represent equivalent completions (after sorting the tail).
        // We need only the earliest representative in the orbit.
        vector<const Perm*> fix;
        for(auto map:stable){
            int y=(*map)[x];
            seen[y]=true;
            if(y==x)fix.push_back(map);
        }
        axes.push_back(x);
        if(!support(axes).empty() && !choose(axes,fix,j+1,invol+(period[x]==2)))return false;
        axes.pop_back();
    }
    return true;
}
bool five(){
    assert(b>=49&&b<=64);
    for(int x:classes)for(int i=0;i<int(ordinary.size());i++){
        forward_move[x][i]=plus_table[x][ordinary[i]];
        backward_move[x][i]=minus_table[x][ordinary[i]];
    }
    vector<int> axes;
    vector<const Perm*> group;
    for(auto& p:units)group.push_back(&p);
    return choose(axes,group,0,0);
}
}
int main(int argc,char** argv){
    assert(argc>=5);
    int stage=stoi(argv[1]);m=stoi(argv[2]);b=stoi(argv[3]);
    n=1;
    for(int k=4;k<argc;k++){
        int x=stoi(argv[k]);
        assert(x>=2&&n<=maxN/x&&(factors.empty()||x%factors.back()==0));
        factors.push_back(x);
        n*=x;
    }
    assert((stage==4 || stage==5) && m>=20 && m<=40);
    initialize();
    bool ok=false;
    if(stage==4)ok=four();
    if(stage==5)ok=five();
    cout<<(ok?"ok":"incomplete")<<' '<<tested<<' '<<irregular<<' '<<filtered<<'\n';
    return ok?0:1;
}
