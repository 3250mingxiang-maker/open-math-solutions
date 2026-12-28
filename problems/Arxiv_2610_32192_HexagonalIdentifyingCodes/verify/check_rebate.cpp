// Integer verifier of the current on edges with two distinguished common neighbors.
// No optimizer, no generated wedge list and no stored estimates of exterior costs.
#define LIFT_LIBRARY
#include "diamond.cpp"
#include <tuple>
#include <unordered_set>
unordered_set<U> possibleCore[6];
using Quad=array<U,4>;
map<Quad,I> table4;
I floor6;
int reserve;
I min_seen=BIG;
long long checked,contacts=0,refined=0,rounds=0,refineHigh=0,refineSpecial=0;
void entry(Quad q,I p){
    auto [it,fresh]=table4.emplace(q,p);
    assert(fresh||it->second==p);
}
void read4(const char* path){
    ifstream f(path);int n;f>>floor6>>reserve>>n;
    assert(f&&floor6>0&&floor6<=6LL*reserve&&7*reserve<=T&&reserve>=0&&n>0);
    for(int i=0;i<n;i++){
        U a,b,u,v;I p;f>>a>>b>>u>>v>>p;
        assert(f&&idx.count(a)&&idx.count(b)&&(!u||idx.count(u))&&(!v||idx.count(v))&&p&&abs(p)<100000000);
        // The input is oriented east, followed by the clockwise and counterclockwise flanks.
        entry({a,b,u,v},p);
        entry({transform(a,9),transform(b,9),transform(v,9),transform(u,9)},p);
        entry({transform(b,6),transform(a,6),transform(u,6),transform(v,6)},-p);
        entry({transform(b,3),transform(a,3),transform(v,3),transform(u,3)},-p);
    }
    cout<<"entries "<<n<<" expanded "<<table4.size()<<" target "<<floor6<<" reserve "<<reserve<<endl;
}
I current(U c,int j,const U*z){
    if(!z[j])return 0;
    int r=(6-j)%6;
    Quad q={transform(c,r),transform(z[j],r),transform(z[(j+5)%6],r),transform(z[(j+1)%6],r)};
    auto p=table4.find(q);
    return p==table4.end()?0:p->second;
}

// A low inactive y gives to its primary neighbors if it has any,
// otherwise to all its active neighbors. A zero flank forbids active
// words in that position. The other three positions are unrestricted.
// A high inactive face splits all its receipts from the first stage
// among its active neighbors, in addition to its first-stage payment.
// The count 7 is a special state meaning "a primary has already been
// found, and the specified recipient is not primary".
map<array<U,5>,I> memo;
// A direct-mapped cache of scores on full 54-bit words. Collisions are
// misses. No information is taken from the LP or from another replay.
int score54(U v){
    static U word[1<<23];
    static int value[1<<23];
    size_t slot=(v*0x9E3779B97F4A7C15ULL)>>(64-23);
    assert(v);
    if(word[slot]!=v){word[slot]=v;value[slot]=cost(v);}
    return value[slot];
}
I share(U w,int e,int h,U c,U prev,U next){
    assert(e>=0&&idx.count(c)&&!idx.count(w));
    auto [ans,inserted]=memo.emplace(array<U,5>{w,U(h),c,prev,next},0);
    if(!inserted)return ans->second;
    bool primary=idx.at(c)<2993;
    auto proj=[](U z,int i){return _pext_u64(z,M[(i+6)%6]);};
    assert(proj(w,h)==proj(c,h+3));
    using Costs=array<I,8>;
    map<U,Costs> live;
    Costs base;base.fill(BIG);
    int centerE=C[idx.at(c)].e;
    base[1]=(centerE>=T?centerE-reserve:0);
    live.emplace(proj(c,h+2),base);
    for(int j=1;j<=5;j++){
        int d=(h+j)%6;
        map<U,Costs> nxt;
        auto visit=[&](U v){
            U start=proj(v,d+4),end=proj(v,d+2);
            // Prune a state that cannot meet an already specified next
            // neighbor or close the path at c. Use the full 42 bits.
            if(j==5 && end!=proj(c,h+4))return;
            if(j==4 && next && end!=proj(next,d+5))return;
            auto it=live.find(start);if(it==live.end())return;
            auto pos=idx.find(v);bool act=pos!=idx.end(),pr=act&&pos->second<2993;
            if(j==1&&(act?v:0)!=prev)return;
            if(j==5&&(act?v:0)!=next)return;
            auto [p,added]=nxt.try_emplace(end);if(added)p->second.fill(BIG);
            if(!act&&!added){
                // Inactive neighbors preserve the count in every mode
                // and add a nonnegative amount. No score lookup is
                // necessary when all possible outputs are dominated.
                bool useful=false;
                for(int i=1;i<=7;i++)if(p->second[i]>it->second[i]){useful=true;break;}
                if(!useful)return;
            }
            int E=score54(v);assert(E!=INF);
            I gain=E>=T?E-reserve:0;
            for(int i=1;i<=7;i++)if(it->second[i]!=BIG){
                int z=i;
                if(i!=7){
                    assert(i<=j);
                    if(e>=T)z+=act;
                    else if(primary)z+=pr;
                    else if(pr)z=7;
                    else z+=act;
                }
                p->second[z]=min(p->second[z],it->second[i]+gain);
            }
        };
        U named=(j==1?prev:(j==5?next:0));
        if(named){
            assert(idx.count(named));
            if(proj(named,d+3)==proj(w,d))visit(named);
        }else{
            // Intersect both prescribed 42-site overlaps before
            // enumerating the seven remaining sites of the next word.
            U middle=M[(d+3)%6],prior=M[(d+4)%6];
            U fixed=_pdep_u64(proj(w,d),middle);
            U rest=FULL^(middle|prior);assert(popcount(rest)==7);
            U test[156];int num=0;
            for(U r:rows)if(!(fixed&r))test[num++]=r;
            for(const auto& entry:live){
                U started=_pdep_u64(entry.first,prior);
                if((started^fixed)&prior&middle)continue;
                for(unsigned q=0;q<128;q++){
                    U v=fixed|started|_pdep_u64(q,rest);
                    bool ok=true;
                    for(int k=0;k<num;k++)if(!(v&test[k])){ok=false;break;}
                    if(ok)visit(v);
                }
            }
        }
        live.swap(nxt);
    }
    ++refined;refineHigh+=e>=T;refineSpecial+=!primary;
    auto p=live.find(proj(c,h+4));
    I q=1000000000;
    if(p!=live.end())for(int i=1;i<=7;i++)if(p->second[i]!=BIG){
        if(e<T){
            assert(p->second[i]>=T-reserve);
            I s=6LL*(e-reserve)+p->second[i];assert(s>=0);
            q=min(q,i==7?I(0):s/i);
        }else{
            assert(i<=6);
            q=min(q,e-reserve+p->second[i]/i);
        }
    }
    return ans->second=q;
}
struct Neighbor{U w;int from,to,e;I gift;};
vector<Neighbor> inside[6],outside[6];
Neighbor* cheapest[6][32][32];
I gap[6][7][32][32];

U rootword,pick[6];
int leftbit[6],rightbit[6];

I low;
// Independently re-evaluate a block by shortest paths. A refinement is
// conditional on BOTH flanks of the particular gap, not reused for a
// different flank. A cheaper estimate can be returned once it suffices.
map<array<U,4>,I> saved;
I pathcheck(int start,int n,U l,U r,I baseline,I needed){
    assert(n>0&&n<=6&&needed>baseline);
    auto&cert=saved[{U(start),U(n),l,r}];cert=max(cert,baseline);
    if(cert>=needed)return cert;
    int a=n==6?-1:rightbit[(start+5)%6],b=n==6?-1:leftbit[(start+n)%6];
    // Store a separate cost for each (position,word), even for the
    // same transition. Only the least one is used in a path.
    struct Item{const Neighbor* p;I v;bool exact;};
    vector<Item> choices[6];
    for(int j=0;j<n;j++)for(const auto&u:outside[(start+j)%6]){
        if((j==0&&a>=0&&u.from!=a)||(j==n-1&&b>=0&&u.to!=b))continue;
        if(u.gift<needed)choices[j].push_back({&u,u.gift,false});
    }
    while(cert<needed){
        ++rounds;
        I upper=needed;Item* witness[6]{};
        for(int source=0;source<32;source++){
            if(a>=0&&source!=a)continue;
            I dist[7][32];Item*last[6][32]{};
            fill_n(dist[0],32,BIG);dist[0][source]=0;
            for(int j=0;j<n;j++){
                fill_n(dist[j+1],32,BIG);
                for(auto&u:choices[j]){
                    I value=dist[j][u.p->from]+u.v;
                    int target=u.p->to;
                    if(value<dist[j+1][target]){
                        dist[j+1][target]=value;last[j][target]=&u;
                    }
                }
            }
            int t=b<0?source:b;
            if(dist[n][t]<upper){
                upper=dist[n][t];
                for(int j=n-1;j>=0;j--){
                    Item*z=last[j][t];assert(z);witness[j]=z;t=z->p->from;
                }
                assert(t==source);
            }
        }
        cert=max(cert,upper);if(cert>=needed)break;
        bool raised=false;
        for(int j=0;j<n;j++){
            Item&u=*witness[j];if(u.exact)continue;
            U left=j==0?l:0,right=j==n-1?r:0;
            I q=share(u.p->w,u.p->e,(start+j+3)%6,rootword,left,right);
            assert(q>=u.v);raised|=q>u.v;u.v=q;u.exact=true;
        }
        if(!raised)break;
    }
    return cert;
}
void consider(I total){
    ++checked;
    for(int j=0;j<6;j++)if(pick[j])total+=current(rootword,j,pick);
    if(total<floor6){
        bool any=false;
        for(int t=0;t<6&&total<floor6;t++)if(pick[t]){
            any=true;
            int n=0;while(!pick[(t+n+1)%6])n++;
            if(!n)continue;
            int j=(t+1)%6,u=(j+n)%6;
            I old=gap[j][n][rightbit[t]][leftbit[u]];
            total+=pathcheck(j,n,pick[t],pick[u],old,floor6-total+old)-old;
        }
        if(!any){
            I old=BIG;for(int j=0;j<32;j++)old=min(old,gap[0][6][j][j]);
            total+=pathcheck(0,6,0,0,old,floor6-total+old)-old;
        }
        if(total<floor6){
            cerr<<"FAIL at word "<<rootword<<" total "<<total<<" target "<<floor6<<endl;
            exit(3);
        }
    }
    low=min(low,total);
}
// Fix the subset of positions in C. Enumerate only its concrete words,
// filling every intervening block by the cheapest compatible exterior path.
void checkMask(unsigned mask,int prev,int first,I val){
    if(!mask){
        int len=5-prev+first;
        I g=gap[(prev+1)%6][len][rightbit[prev]][leftbit[first]];
        if(g<BIG)consider(val+g);
        return;
    }
    int i=countr_zero(mask);
    for(auto &x:inside[i]){
        I g=prev<0?0:gap[prev+1][i-prev-1][rightbit[prev]][x.from];
        if(g==BIG)continue;
        pick[i]=x.w;leftbit[i]=x.from;rightbit[i]=x.to;
        checkMask(mask&(mask-1),i,prev<0?i:first,val+g+x.gift);
        pick[i]=0;
    }
}
void distances(){
    for(int i=0;i<6;i++){
        for(auto&r:cheapest[i])fill_n(r,32,nullptr);
        for(auto&x:outside[i]){
            Neighbor*&p=cheapest[i][x.from][x.to];
            if(!p||p->gift>x.gift)p=&x;
        }
    }
    for(int s0=0;s0<6;s0++){
        for(int a=0;a<32;a++){
            fill_n(gap[s0][0][a],32,BIG);gap[s0][0][a][a]=0;
            for(int d=1;d<=(s0==0?6:5);d++){
                int i=(s0+d-1)%6;
                auto old=gap[s0][d-1][a],now=gap[s0][d][a];
                fill_n(now,32,BIG);
                for(int b=0;b<32;b++)if(old[b]<BIG)for(int e=0;e<32;e++){
                    auto p=cheapest[i][b][e];if(!p)continue;
                    I val=old[b]+p->gift;
                    if(val<now[e]){now[e]=val;}
                }
            }
        }
    }
}
void verify(Region const&c){
    rootword=c.word;
    I initial=6LL*(c.e>=T?reserve:c.e);
    bool primary=idx.at(rootword)<2993;
    for(int i=0;i<6;i++){
        inside[i].clear();outside[i].clear();
        adjacent(c.word,i,[&](U w,int e,int a,int b){
            ++contacts;
            if(idx.count(w))inside[i].push_back({w,a,b,e,e>=T?e-reserve:0});
            else if(!primary&&e<T)outside[i].push_back({w,a,b,e,0});
            else{
                // Any low exterior has at most five C neighbors.
                int k=0;
                if(e<T){
                    for(int d=0;d<6;d++)k+=int(possibleCore[d].count(_pext_u64(w,M[d])));
                    assert(k>0);
                }
                I least=e>=T?e-reserve:(6LL*e+T-7LL*reserve)/min(5,k);
                outside[i].push_back({w,a,b,e,least});
            }
        });
    }
    low=BIG;distances();memo.clear();saved.clear();
    I all=BIG;
    for(int a=0;a<32;a++)all=min(all,gap[0][6][a][a]);
    if(all<BIG)consider(initial+all);
    for(unsigned mask=1;mask<64;mask++)checkMask(mask,-1,-1,initial);
    assert(low>=floor6);min_seen=min(min_seen,low);
}
int main(int argc,char**argv){
    assert(argc==3||argc==4);
    int stride=argc==3?1:2;
    int start=stride==1?0:stoi(argv[3]);assert(start>=0&&start<stride);
    readData();readCenters("core6750000_1.txt");
    assert(C.size()==2993);
    for(auto [w,i]:idx)for(int d=0;d<6;d++)
        possibleCore[d].insert(_pext_u64(w,M[(d+3)%6]));
    readCenters(argv[2]);
    for(auto&c:C)for(U mask:rows)assert(c.word&mask);
    read4(argv[1]);
    int done=0;
    for(size_t i=start;i<C.size();i+=stride){
        verify(C[i]);
        if(++done%500==0)cout<<"centers checked "<<done<<" refinements "<<refined<<endl;
    }
    assert(min_seen>=floor6&&min_seen<BIG);
    if(stride==2){
        assert(done==(int(C.size())+1-start)/2);
        cout<<"SLICE "<<start<<" "<<C.size()<<" "<<done<<" "<<contacts<<" "<<rounds<<" "
            <<checked<<" "<<refined<<" "<<refineHigh<<" "<<refineSpecial<<" "
            <<min_seen<<" "<<floor6<<endl;
        return 0;
    }
    cout<<"centers "<<C.size()<<" legal contacts "<<contacts<<" path checks "<<rounds
        <<" compressed rings "<<checked<<" refinements "<<refined<<endl;
    cout<<"high senders refined "<<refineHigh<<" special recipients refined "<<refineSpecial<<endl;
    cout<<"PASS min "<<min_seen<<" guaranteed "<<floor6<<endl;
    return 0;
}
