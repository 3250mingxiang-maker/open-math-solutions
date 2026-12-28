// Complete oriented-row score test for a quotient Q of order <= 32.
// A failure or node limit is inconclusive.  See quotient_exact.md.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
constexpr int MAX=32;
using V=array<int,MAX>;
static int p,h=1,m,w,addq[MAX][MAX],inv[MAX],sizes[MAX],minscore[MAX+1][MAX+1];
static vector<int> rad,dirs,twos;
static int need;
static long long nodes,cap,leaves,shortcuts,profiles;
static int failed[MAX],bad;
static int tri(int k){return k*(k+1)/2;}
static bool search(int i,int rem,const V& old){
    if(++nodes>cap)return false;
    int mn=*min_element(old.begin(),old.begin()+h);
    // Extending by any one central count in each unknown row translates all
    // residues together. Two distinct old maximizers stay distinct.
    if(mn+2*minscore[w-i][rem]>=need){++shortcuts; return true;}
    if(i==w){
        assert(rem==0); ++leaves;
        for(int j=0;j<h;j++)if(old[j]>=0 && old[j]<need){
            bad=j;
            copy(sizes,sizes+w,failed);
            return false;
        }
        return true;
    }
    int l=max(0,rem-(w-i-1)*p),u=min(rem,p);
    for(int a=l;a<=u;a++){
        sizes[i]=a;
        if(!a){if(!search(i+1,rem,old))return false; continue;}
        V cur;cur.fill(-10000);
        for(int t=0,x=0;t<=a;t++,x=addq[x][dirs[i]]){
            int inc=2*t*(a-t);
            for(int j=0;j<h;j++)if(old[j]>=0){
                int c=old[j]+inc;
                int& z=cur[addq[x][j]];
                if(c>z)z=c;
                else if(c==z)z|=1;
            }
        }
        if(!search(i+1,rem-a,cur))return false;
    }
    return true;
}
int main(int argc,char** argv){
    assert(argc>=5);
    p=stoi(argv[1]);m=stoi(argv[2]);cap=stoll(argv[3]);
    assert(p>2&&p<400&&m>0&&m<=MAX&&cap>0);
    for(int i=2;i<p;i++)assert(p%i);
    for(int j=4;j<argc;j++){
        int d=stoi(argv[j]);assert(d>=2&&d<=MAX/h);rad.push_back(d);h*=d;
    }
    for(int i=0;i<h;i++)for(int j=0;j<h;j++){
        int t=0,k=1;
        for(int d:rad){t+=((i/k+j/k)%d)*k;k*=d;}
        addq[i][j]=t;if(t==0)inv[i]=j;
    }
    for(int i=1;i<h;i++){
        if(inv[i]==i)twos.push_back(i);
        if(i<inv[i])dirs.push_back(i);
    }
    auto order=[](int x){int t=1,y=x;while(y){y=addq[y][x];++t;}return t;};
    stable_sort(dirs.begin(),dirs.end(),[&](int a,int b){return order(a)>order(b);});
    w=dirs.size();
    assert(twos.size()<=15);
    need=2*p-1;
    for(int i=1;i<=w;i++)for(int j=0;j<=m;j++){
        int b=j/i,r=j%i;
        minscore[i][j]=(i-r)*(b*b/4)+r*((b+1)*(b+1)/4);
    }
    // For each total and each occupied involution span keep the smallest
    // possible signed-row contribution. Include all choices of zero row.
    map<pair<int,uint32_t>,int> cases;
    for(unsigned u=0;u<(1u<<twos.size());u++){
        int b=__builtin_popcount(u);
        uint32_t span=1;
        for(int j=0;j<int(twos.size());j++)if((u>>j)&1){
            auto before=span;
            for(int x=0;x<h;x++)if((before>>x)&1)span|=uint32_t(1)<<addq[x][twos[j]];
        }
        for(int z=0;z<=min(m,p/2);z++)for(int bsum=b;bsum<=m-z;bsum++){
            if(!b && bsum)break;
            int base=tri(z);
            if(b){
                int t=bsum/b,r=bsum%b;
                base+=(b-r)*tri(t-1)+r*tri(t);
            }
            int rem=m-z-bsum;
            if(rem>w*p||base>=p)continue;
            auto key=make_pair(rem,span);
            if(!cases.count(key)||base<cases[key])cases[key]=base;
        }
    }
    bool ok=true;
    for(auto [key,base]:cases){
        auto [rem,span]=key;
        ++profiles;
        V initial;initial.fill(-10000);
        for(int j=0;j<h;j++)if((span>>j)&1)initial[j]=2*base;
        if(!search(0,rem,initial)){
            ok=false;
            if(nodes<=cap){
                cout<<"unresolved "<<rem<<" "<<span<<" "<<base<<" "<<bad;
                for(int j=0;j<w;j++)cout<<" "<<failed[j];
                cout<<"\n";
            }
            break;
        }
    }
    cout<<(ok?"pass":nodes>cap?"cap":"score")<<" "<<p<<" "<<h<<" "<<m<<" "<<profiles<<" "<<cases.size()<<" "<<nodes<<" "<<leaves<<" "<<shortcuts<<"\n";
}
