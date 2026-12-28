// Exploratory conditional pricing model. Ring gaps store both end words.
// The delivered certificate is checked independently of this program.
#define LIFT_LIBRARY
#include "diamond.cpp"
#include <unordered_set>
#include <tuple>
using K4=array<U,4>;
struct Hash4 { size_t operator()(const K4&q)const{U b=1;for(auto a:q){b=(b+a)*0x9E3779B97F4A7C15ULL;b^=b>>29;}return b;} };
unordered_map<K4,int,Hash4> tag;
vector<K4> names(1);
int label(U x,U y,U l,U r,int j){
    if(!y)return 0;
    int k=(6-j)%6;
    x=transform(x,k);y=transform(y,k);l=transform(l,k);r=transform(r,k);
    auto sy=[](int i,U u,U v,U a,U b)->K4{return {transform(u,i),transform(v,i),transform(a,i),transform(b,i)};};
    K4 front=min(K4{x,y,l,r},sy(9,x,y,r,l)),back=min(sy(6,y,x,l,r),sy(3,y,x,r,l));
    if(front==back)return 0;
    auto [p,ins]=tag.emplace(min(front,back),int(names.size()));
    if(ins)names.push_back(p->first);return front<back?p->second:-p->second;
}
constexpr int CAP=600000000;
constexpr int N0=2993;
int t0;
unordered_set<U> pc[6];
struct Ext {U w;int e,lb;int f,z;};
struct Gap {int start,n,l,r,lo;bool done;U actual[6];};
struct Row3{int sum,k[6],g[3];};
vector<Gap> gaps(1);
vector<Row3> records;
struct Base {vector<Ext> out[6],in[6];int from,to;};
vector<Base> systems;
int root3;
int pick3[6];
int dist3[6][7][32][32];
map<array<int,4>,int> gids;
int gapid(int s,int n,int l,int r){
    auto& A=systems[root3];
    auto [p,ins]=gids.emplace(array<int,4>{s,n,l,r},int(gaps.size()));
    if(ins){
        int b=0;
        if(n==6){b=CAP;for(int i=0;i<32;i++)b=min(b,dist3[0][6][i][i]);}
        else b=dist3[s][n][A.in[(s+5)%6][l].z][A.in[(s+n)%6][r].f];
        gaps.push_back({s,n,l,r,b,false});
    }
    return p->second;
}
void addrec(int z){
    Row3 a{};a.sum=z;int ng=0;
    auto&B=systems[root3];U x[6]{};
    bool some=false;
    for(int j=0;j<6;j++)if(pick3[j]>=0){x[j]=B.in[j][pick3[j]].w;some=true;}
    if(!some)a.g[0]=gapid(0,6,-1,-1);
    for(int j=0;j<6;j++)if(x[j]){
        a.k[j]=label(C[root3].word,x[j],x[(j+5)%6],x[(j+1)%6],j);
        if(!x[(j+1)%6]){
            int n=1;while(!x[(j+1+n)%6])n++;
            a.g[ng++]=gapid((j+1)%6,n,pick3[j],pick3[(j+1+n)%6]);
        }
    }
    records.push_back(a);
}
void extend3(int first,int f,int last,int z,int sum){
    auto&B=systems[root3];
    if(dist3[(last+1)%6][5-last+first][z][f]<CAP)addrec(sum);
    for(int j=last+1;j<6;j++)for(int i=0;i<int(B.in[j].size());i++){
        auto&x=B.in[j][i];if(dist3[(last+1)%6][j-last-1][z][x.f]==CAP)continue;
        pick3[j]=i;extend3(first,f,j,x.z,sum+x.lb);pick3[j]=-1;
    }
}
void generate(){
    systems.resize(C.size());
    for(auto [w,i]:idx)if(i<N0)for(int d=0;d<6;d++)pc[d].insert(_pext_u64(w,M[(d+3)%6]));
    records.reserve(6000000);gaps.reserve(1400000);tag.reserve(480000);
    for(root3=0;root3<int(C.size());root3++){
        auto&B=systems[root3];auto&c=C[root3];
        for(int d=0;d<6;d++){
            adjacent(c.word,d,[&](U w,int e,int f,int z){
                int b=e>=T?e-t0:0;
                if(idx.count(w))B.in[d].push_back({w,e,b,f,z});
                else{
                    if(e<T&&root3<N0){
                        int k=0;for(int i=0;i<6;i++)k+=(int)pc[i].count(_pext_u64(w,M[i]));
                        assert(k);b=(6*e+T-7*t0)/min(5,k);
                    }
                    B.out[d].push_back({w,e,b,f,z});
                }
            });
            sort(B.out[d].begin(),B.out[d].end(),[](auto&x,auto&y){return x.lb<y.lb;});
        }
        for(int d=0;d<6;d++){
            int V[32][32];for(auto&r:V)fill_n(r,32,CAP);
            for(auto&a:B.out[d])V[a.f][a.z]=min(V[a.f][a.z],a.lb);
            for(int a=0;a<32;a++)for(int b=0;b<32;b++){
                dist3[d][0][a][b]=a==b?0:CAP;
                dist3[d][1][a][b]=V[a][b];
            }
        }
        for(int d=0;d<6;d++)for(int n=2;n<=6;n++){
            for(int a=0;a<32;a++){
                auto now=dist3[d][n][a],before=dist3[d][n-1][a];fill_n(now,32,CAP);
                for(int k=0;k<32;k++)if(before[k]<CAP)for(int b=0;b<32;b++)now[b]=min(now[b],before[k]+dist3[(d+n-1)%6][1][k][b]);
            }
        }
        gids.clear();fill_n(pick3,6,-1);B.from=(int)records.size();
        int sum=6*(c.e>=T?t0:c.e);
        for(int a=0;a<32;a++)if(dist3[0][6][a][a]<CAP){addrec(sum);break;}
        for(int j=0;j<6;j++)for(int i=0;i<int(B.in[j].size());i++){
            auto&x=B.in[j][i];pick3[j]=i;extend3(j,x.f,j,x.z,sum+x.lb);pick3[j]=-1;
        }
        B.to=int(records.size());
    }
    cerr<<"orbits "<<C.size()<<" records "<<records.size()<<" gaps "<<gaps.size()<<" variables "<<names.size()-1<<endl;
}
// For each inactive low face seen from an active one, minimize over the
// five other neighbors. Forbid active words at a wildcard flank.
unordered_map<K4,int,Hash4> response;
long long rounds3=0;
int refine(const Ext&x,int d,U cur,U left,U right){
    int r=(9-d)%6;
    U a=transform(x.w,r),b=transform(cur,r),l=transform(left,r),q=transform(right,r);
    K4 key{a,b,l,q};
    auto [it,ins]=response.emplace(key,0);if(!ins)return it->second;
    int first=(int)_pext_u64(b,M[2]&~M[3]),last=(int)_pext_u64(b,M[4]&~M[3]);
    bool prim=idx.at(cur)<N0;
    if(x.e<T&&!prim&&((l&&idx.at(l)<N0)||(q&&idx.at(q)<N0)))return it->second=0;
    I dp[7][32];for(auto&row:dp)fill_n(row,32,BIG);
    int ec=C[idx.at(cur)].e;
    dp[0][first]=(x.e>=T?0:6LL*(x.e-t0))+(ec>=T?ec-t0:0);
    for(int i=1;i<6;i++){
        I z[7][32];for(auto&row:z)fill_n(row,32,BIG);
        auto offer=[&](U w,int e,int f,int v){
            auto j=idx.find(w);bool ina=j!=idx.end(),pr=ina&&j->second<N0;
            if((i==1&&((l!=0)!=ina||l&&w!=l))||(i==5&&((q!=0)!=ina||q&&w!=q)))return;
            int gain=e>=T?e-t0:0;
            for(int k=0;k<7;k++)if(dp[k][f]!=BIG){
                int h=x.e>=T?k+ina:(prim?k+pr:((k==6||pr)?6:k+ina));
                z[h][v]=min(z[h][v],dp[k][f]+gain);
            }
        };
        if((i==1&&l)||(i==5&&q)){
            U w=i==1?l:q;
            if(_pext_u64(w,M[(i+3)%6])==_pext_u64(a,M[i]))
                offer(w,cost(w),int(_pext_u64(w,M[(i+4)%6]&~M[(i+3)%6])),int(_pext_u64(w,M[(i+2)%6]&~M[(i+3)%6])));
        }else adjacent(a,i,offer);
        for(int k=0;k<7;k++)copy_n(z[k],32,dp[k]);
    }
    I v=CAP;
    if(dp[6][last]<BIG)v=0;
    for(int k=0;k<=5;k++)if(dp[k][last]<BIG)v=min(v,dp[k][last]/(1+k));
    if(x.e>=T)v=min<I>(CAP,v+x.e-t0);
    assert(v>=x.lb);return it->second=int(v);
}
int resolve(int id,int i,int threshold,bool full=false){
    auto&g=gaps[id]; if(g.done||(!full&&g.lo>=threshold))return g.lo;
    int s=g.start,n=g.n;auto&B=systems[i];auto y=C[i].word;
    const Ext *prev=n==6?nullptr:&B.in[(s+5)%6][g.l],*next=n==6?nullptr:&B.in[(s+n)%6][g.r];
    int from=prev?prev->z:-1,to=next?next->f:-1;
    struct Candidate{const Ext*x;int cost;bool fixed;};
    vector<Candidate> cand[6];
    int cap=full?CAP:min(CAP,threshold);
    for(int j=0;j<n;j++){
        auto&v=B.out[(s+j)%6];
        for(auto&x:v){
            if(x.lb>=cap)break;
            if((j==0&&prev&&from!=x.f)||(j==n-1&&next&&to!=x.z))continue;
            cand[j].push_back({&x,x.lb,false});
        }
    }
    for(;;){
        rounds3++;I best=cap;Candidate *got[6]{};
        for(int start=max(0,from);start<(from<0?32:from+1);start++){
            I dp[7][32];Candidate* step[6][32];
            fill_n(dp[0],32,BIG);dp[0][start]=0;
            for(int j=0;j<n;j++){
                fill_n(dp[j+1],32,BIG);
                for(auto&x:cand[j]){
                    auto&a=*x.x;I z=dp[j][a.f]+x.cost;
                    if(z<dp[j+1][a.z]){dp[j+1][a.z]=z;step[j][a.z]=&x;}
                }
            }
            int h=to<0?start:to;
            if(dp[n][h]<best){
                best=dp[n][h];
                for(int j=n-1;j>=0;j--){got[j]=step[j][h];h=got[j]->x->f;}
            }
        }
        if(best>=cap){g.lo=max(g.lo,cap);if(cap==CAP)g.done=true;return g.lo;}
        bool changed=false;
        for(int j=0;j<n;j++){
            auto&c=*got[j];g.actual[j]=c.x->w;
            if(!c.fixed){
                int z=refine(*c.x,(s+j)%6,y,j==0&&prev?prev->w:0,j==n-1&&next?next->w:0);
                changed|=z>c.cost;c.cost=z;c.fixed=true;
            }
        }
        if(!changed){g.lo=int(best);g.done=true;return g.lo;}
    }
}
I raw3(Row3 const&a){I z=a.sum;for(int h:a.g)z+=gaps[h].lo;return z;}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);assert(argc==3);t0=atoi(argv[2]);
    readData();readCenters("core6750000_1.txt");assert(C.size()==N0);readCenters(argv[1]);
    generate();
    string fn="flank6_"+to_string(t0)+".tmp";
    {ifstream ff(fn,ios::binary);K4 k;int z;int oldn;
     if(ff.read((char*)&oldn,4)&&oldn>=N0&&oldn<=(int)C.size()){
        bool ok=true;
        for(int i=0;i<oldn;i++){U w;ff.read((char*)&w,8);if(w!=C[i].word)ok=false;}
        unordered_set<U> nkeys[6];
        for(auto [w,i]:idx)if(i>=oldn)for(int d=0;d<6;d++)nkeys[d].insert(_pext_u64(w,M[(d+3)%6]));
        if(ok)while(ff.read((char*)&k,sizeof(k))&&ff.read((char*)&z,4)){
            bool copy=true;
            for(int d=0;d<6;d++)if(nkeys[d].count(_pext_u64(k[0],M[d])))copy=false;
            if(copy)response[k]=z;
        }
     }
     cerr<<"cached "<<response.size()<<endl;
    }
    size_t oldsize=0;
    FILE*f=fopen("key6.bin","wb");assert(f);fwrite(names.data()+1,32,names.size()-1,f);fclose(f);
    cout<<names.size()-1<<" "<<records.size()<<endl;
    int limit,how;vector<int> p(names.size());
    while(cin>>limit>>how){
        if(limit<0){
            ofstream out("cand6contacts.txt");
            while(how--){
                int a;cin>>a;
                int i=0;while(systems[i].to<=a)i++;
                out<<a<<" "<<i;
                for(int h:records[a].g)if(h){
                    resolve(h,i,CAP,true);
                    auto&g=gaps[h];for(int j=0;j<g.n;j++)if(g.actual[j])out<<" "<<canon(g.actual[j])<<" "<<cost(g.actual[j])+L;
                }
                out<<"\n";
            }
            out.close();cout<<"end"<<endl;continue;
        }
        for(int i=1;i<(int)p.size();i++)cin>>p[i];assert(cin);
        long long bad=0;I mn=BIG;
        for(int i=0;i<int(C.size());i++){
            auto&B=systems[i];vector<pair<I,int>> fail;
            for(int a=B.from;a<B.to;a++){
                auto&r=records[a];I z=raw3(r);
                for(int k:r.k)z+=k>0?p[k]:-p[-k];
                if(z<limit){
                    for(int h:r.g)if(h&&!gaps[h].done){
                        int old=gaps[h].lo;
                        z+=resolve(h,i,int(min<I>(CAP,max<I>(limit-z+old,limit+2000000))))-old;
                        if(z>=limit)break;
                    }
                    if(z<limit){
                        for(int h:r.g)if(h&&!gaps[h].done){int old=gaps[h].lo;z+=resolve(h,i,CAP,true)-old;}
                        if(z<limit){fail.push_back({z,a});bad++;}
                    }
                }
                mn=min(mn,z);
            }
            if(int(fail.size())>how){nth_element(fail.begin(),fail.begin()+how,fail.end());fail.resize(how);}
            for(auto [z,a]:fail){auto&r=records[a];cout<<raw3(r)<<" "<<a;for(int k:r.k)cout<<" "<<k;cout<<"\n";}
        }
        if(oldsize!=response.size()){
            ofstream ff(fn,ios::binary);int n=int(C.size());ff.write((char*)&n,4);
            for(auto& c:C)ff.write((char*)&c.word,8);
            for(auto&[k,z]:response){ff.write((char*)&k,sizeof(k));ff.write((char*)&z,4);}
            oldsize=response.size();
        }
        cout<<"end "<<mn<<" "<<bad<<" "<<response.size()<<" "<<rounds3<<endl;
    }
}
