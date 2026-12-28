// Try to certify a doubly covered interval for every list of row sizes.
// An unfinished search returns INF. The independent verifier checks all
// reported successes, without trusting this accelerator.
#include <algorithm>
#include <cstdint>
#include <cassert>
#ifdef NDEBUG
#error "assertions required"
#endif
using namespace std;
namespace {
constexpr int INF=10000;
constexpr int lim=128;
constexpr int ht=38;
constexpr int W=35*60+1;
int cap,span;
int bounds[lim+1][lim+1][lim+1];
using Row=int[lim+1];
Row *kbound;
unsigned long long todo;
struct State {
    uint8_t s,d;
    void update(State v) {
        d=max({int(d),int(v.d),s+v.s-cap});
        s=max(s,v.s);
    }
};
// Single and double supports when the factors use disjoint positions.
State combine(State a,State b){
    if(!a.s||!b.s)return {0,0};
    if(a.s==cap && (a.d==cap || b.s>=2 || b.d>0))return {(uint8_t)cap,(uint8_t)cap};
    int p=kbound[a.s][b.s];
    int q;
    if(a.s+b.s>=cap+2) q=cap;
    else{
        q=max(kbound[a.s][b.d],kbound[a.d][b.s]);
        int D=min(a.s,b.s);
        if(D>=2)q=max(q,(a.s*b.s-cap+D-2)/(D-1));
    }
    return {(uint8_t)p,(uint8_t)q};
}
State rows[lim+1][lim+1][lim+1];
using tupleRow=State[lim+1];
tupleRow *row;
bool pre[lim+1]={};
void prepare(int h,const int* thresholds){
    row=rows[h];kbound=bounds[h];
    if(pre[h])return;
    pre[h]=true;
    assert(h<=lim);
    for(int x=1;x<=h;x++)for(int y=1;y<=h;y++){
        int z=h;
        if(x+y<=h)for(int d=1;d<=h;d++)if(h%d==0)
            z=min(z,((x+d-1)/d+(y+d-1)/d-1)*d);
        kbound[x][y]=z;
    }
    for(int n=1;n<=h;n++){
        for(int r=0;r<=n;r++){
            int k=min(n-r,r);
            int s=1,d=0;
            if(k>=1)s=n-int(k==2&&((n&(n-1))==0)&&h%n==0);
            if(k>=2){
                int remain=n-k+2;
                int count=2*remain-h-(h&-h);
                if(k>=3 && h%2==0 && remain+1>h/2)count=2*remain-h;
                if(count>=1)s=h;
                if(count>=3)d=h;
                if(k>=thresholds[n])s=d=h;
            }
            int entry=thresholds[h+1+n*(n+1)/2+r];
            s=max(s,entry/256);
            d=max(d,entry%256);
            assert(d<=s&&s<=h);
            row[n][r]={(uint8_t)s,(uint8_t)d};
        }
    }
}
static State dp[ht+1][W];
int packed(int count){
    int u=count/cap;
    return (u+1)*(count-u*cap)+u*(u+1)*cap/2;
}
int visit(int j,int left,int weight,int goal){
    if(todo==0)return INF;
    --todo;
    auto p=dp[j];
    if(!left){
        int i=weight/2;
        while(i>=0 && p[i].d==cap)i--;
        // Empty interval is valid but does not certify a large width.
        return max(1,i+1);
    }
    // Append unchosen rows to an interval and then reflect.
    if(weight>=span && j>=2){
        int total=weight+left*j+packed(left);
        int x=0;
        for(int y=0;y<=weight&&x<=goal;y++){
            if(p[y].d<cap)x=y+1;
            if(y-x+1>=span-(left-1)/cap && 2*(weight-y)<=total)return max(1,x);
        }
    }
    if(weight+left*(span+1)-packed(left)<2*goal && goal>0)return goal;
    assert(j<span);
    int low=max(0,left-cap*(span-j-1)),high=min(cap,left);
    int worst=1;
    auto dest=dp[j+1];
    for(int n=low;n<=high;n++){
        int next=weight+n*(j+1);
        if(n==0){
            copy_n(p,weight+1,dest);
        }else{
            fill_n(dest,next+1,State{0,0});
            for(int i=0;i<=weight;i++)if(p[i].s)for(int a=0;a<=n;a++){
                auto &o=dest[i+(j+1)*a];
                if(o.d<cap)o.update(combine(p[i],row[n][a]));
            }
        }
        int B=visit(j+1,left-n,next,goal);
        worst=max(worst,B);
        if(worst>goal)return INF;
    }
    return worst;
}
}
extern "C" int occupancy(int h,int L,int n,int kernel,int goal,
                          int maxnodes,const int* thresholds){
    cap=h;
    span=L;
    if(h<1||L<1||L>ht||h>lim||L*n>=W||goal<1||n<1||
       kernel<1||kernel>h||n>L*h||maxnodes<=0)return INF;
    todo=maxnodes;
    prepare(h,thresholds);
    dp[0][0]={(uint8_t)kernel,0};
    int b=visit(0,n,0,goal);
    return b<=goal?b:INF;
}


namespace {
int modulus,limitTotal,goalTop,bestWeight;
int original,firstSize,lastSize,inKernel,endpoint,quota;
const int *budgetBy,*marginBy;
bool restores(int gap,int weight){
    for(int r=firstSize;r<=lastSize;r++){
        int floor=packed(max(0,r-inKernel));
        int extra=packed(max(0,r-inKernel-original));
        int len=max(floor,weight+extra)+1-2*gap;
        if(len>=modulus||len*cap>budgetBy[r-firstSize])return true;
        if(r<lastSize&&len<modulus/2&&2*len*cap<=budgetBy[r+1-firstSize]){
            if(len<1)return false;
            int width=cap*len;
            int spill=cap*max(0,len+2*gap-(modulus+1)/2);
            int a=2*(r-firstSize);
            int both=width+max(width+marginBy[a],marginBy[a+1])-spill;
            if(both<=budgetBy[r+1-firstSize])return false;
        }
    }
    return gap<=endpoint;
}
int divisor(int a,int b){
    while(b){
        int t=a%b;
        a=b;b=t;
    }
    return a;
}

// Binary masks for the direct test when each layer has one possible point.
using I=uint64_t;
constexpr int words=(W+63)/64+1;
struct Masks {
    I one[words],two[words];
    void add(const Masks& p,int w,int j){
        I a=0,b=0;
        for(int r=0;r<=(w+j)/64;r++){
            I x=(r<=w/64?p.one[r]:0),y=(r<=w/64?p.two[r]:0);
            I u=a|(x<<j),v=b|(y<<j);
            one[r]=x|u;
            two[r]=y|v|(u&x);
            a=x>>(64-j);b=y>>(64-j);
        }
    }
    bool unique_layer(int i)const{
        return !(two[i/64]>>(i%64)&1);
    }
    // Look for a consecutive run of double-covered positions.
    bool enough(int w,int total,int len,int gap)const{
        if(gap<1||w<len)return false;
        int y=max(len-1,w-total/2);
        const int top=min(w,gap+len-1);
        while(y<=top){
            int lo=y-len+1;
            I mask=~I(0)>>(63-y%64);
            I bad=~two[y/64]&mask;
            if(y/64==lo/64)bad&=(~I(0)<<(lo%64));
            if(bad)y=64*(y/64)+63-__builtin_clzll(bad)+len;
            else{
                if(y/64==lo/64)return true;
                bad=~two[lo/64]&(~I(0)<<(lo%64));
                if(!bad)return true;
                y=64*(lo/64)+63-__builtin_clzll(bad)+len;
            }
        }
        return false;
    }
    bool valid(int w)const{
        int used=0;
        if(w<modulus){
            for(int j=0;j<=w/64;j++)used+=__builtin_popcountll(one[j]);
            return used<=limitTotal;
        }
        bool unique=false;
        for(int i=0;i<modulus;i++){
            int count=0;
            for(int j=i;j<=w;j+=modulus)count+=int((one[j/64]>>(j%64))&1)+!unique_layer(j);
            used+=count>0;
            unique=unique||count==1;
        }
        return unique&&used<=limitTotal;
    }
};
Masks support[ht+1];
int radiusAt[W+1];
int gapFor(int w){
    if(radiusAt[w]<0){
        int a=0,b=w/2+2;
        while(b-a>1){
            int c=(a+b)/2;
            if(restores(c,w))a=c;else b=c;
        }
        radiusAt[w]=a;
    }
    return radiusAt[w];
}
void integer_fit(int k,int left,int w,int factor){
    if(w+left*(span+1)-packed(left)<=bestWeight)return;
    if(--quota<0){bestWeight=goalTop;return;}
    const Masks &src=support[k];
    int minimum=max(bestWeight+1,w+span+(left-1)*k+packed(left-1));
    if(minimum>goalTop)return;
    if(src.enough(w,minimum,span-left+1,gapFor(minimum)))return;
    if(left==1){
        if(divisor(factor,span)!=1)return;
        auto& a=support[span];
        a.add(src,w,span);
        int weight=w+span;
        int g=weight/2;
        while(g>0&&!a.unique_layer(g))--g;
        if(!restores(g+1,weight)&&a.valid(weight))bestWeight=weight;
        return;
    }
    int low=max(k+1,bestWeight+1-w-(left-1)*(span+1)+packed(left-1));
    int high=min(span+1-left,(goalTop-w-span-packed(left-2))/(left-1));
    for(int j=high;j>=low&&bestWeight<goalTop;j--){
        if(w+j+(left-1)*(span+1)-packed(left-1)<=bestWeight)break;
        support[j].add(src,w,j);
        integer_fit(j,left-1,w+j,divisor(factor,j));
    }
}

void fitting(int j,int left,int weight,int factor){
    if(--quota<0){bestWeight=goalTop;return;}
    if(weight+left*j+packed(left)>goalTop||weight+left*(span+1)-packed(left)<=bestWeight)return;
    if(!left){
        if(j!=span||factor!=1)return;
        int sum=0;bool full=true;
        for(int k=0;k<modulus;k++){
            int mass=0,repeat=0;
            for(int r=k;r<=weight;r+=modulus){
                mass=max(mass,(int)dp[j][r].s);
                repeat=max(repeat,(int)dp[j][r].d);
            }
            sum+=mass;
            full=full&&(repeat==cap);
        }
        if(sum<=limitTotal&&!full){
            int gap=weight/2;
            while(gap>=0&&dp[j][gap].d==cap)--gap;
            if(!restores(max(1,gap+1),weight))bestWeight=weight;
        }
        return;
    }
    if(j==span)return;
    auto src=dp[j],dest=dp[j+1];
    int minimum=max(bestWeight+1,weight+span+(left-1)*j+packed(left-1));
    int len=span-(left-1)/cap;
    if(weight>=len && minimum<=goalTop){
        int limit=gapFor(minimum);
        for(int x=0,y=0;y<=weight&&x<=limit;++y){
            if(src[y].d<cap)x=y+1;
            if(y-x+1>=len&&2*(weight-y)<=minimum&&limit>=1)return;
        }
    }
    int high=min(cap,left),low=max(0,left-cap*(span-j-1));
    for(int n=low;n<=high&&bestWeight<goalTop;n++){
        int w=weight+(j+1)*n;
        if(w+(left-n)*(span+1)-packed(left-n)<=bestWeight)break;
        if(n){
            fill_n(dest,w+1,State{0,0});
            for(int k=0;k<=weight;k++)if(src[k].s)for(int a=0;a<=n;a++){
                auto& value=dest[k+a*(j+1)];
                if(value.d<cap)value.update(combine(src[k],row[n][a]));
            }
        }else copy_n(src,weight+1,dest);
        fitting(j+1,left-n,w,n?divisor(factor,j+1):factor);
    }
}
}
extern "C" int highest(int h,int L,int n,int kernel,int q,int budget,int top,
                        const int* thresholds,int c,int m,int kernelLimit,int stop,
                        int allowance,int lower,const int* history,const int* margin){
    marginBy=margin;
    original=n;firstSize=c;lastSize=m;inKernel=kernelLimit;
    endpoint=stop;quota=allowance;budgetBy=history;
    assert(h>=1&&h<=lim&&L>=1&&L<=ht&&n>=1&&n*L<W&&n<=L*h);
    assert(kernel>=1&&kernel<=h&&q>2*L&&budget<=q*h);
    cap=h;span=L;
    prepare(h,thresholds);
    dp[0][0]={(uint8_t)kernel,0};
    modulus=q;limitTotal=budget;goalTop=top;bestWeight=lower-1;
    fill_n(radiusAt,n*L+1,-1);
    if(h==1){
        support[0].one[0]=1;support[0].two[0]=0;
        integer_fit(0,n,0,0);
    }else fitting(0,n,0,0);
    return bestWeight;
}
namespace {
int allowedNodes,initialCount,needWrap;
const int *tolerance,*quick;
bool deficit(int j,int left,int w,int factor){
    int used=initialCount-left;
    if(w<=quick[used]||w+left*(span+1)-packed(left)<needWrap)return true;
    if(--allowedNodes<0)return false;
    auto a=dp[j],b=dp[j+1<ht+1?j+1:0];
    int maximum=cap*(w+1)-tolerance[used];
    if(maximum<=cap*(w+1)){
        for(int u=0;u<=w;u++)maximum-=a[u].s;
        if(maximum<=0)return true;
    }
    if(!left)return factor!=1||j!=span;
    if(j>=span)return true;
    int l0=max(0,left-cap*(span-j-1));
    int l1=min(cap,left);
    for(int n=l0;n<=l1;n++){
        if(n==left && j+1<span)break;
        int x=w+(j+1)*n;
        if(x<=quick[used+n] || x+(span+1)*(left-n)-packed(left-n)<needWrap)continue;
        if(n==0)copy_n(a,w+1,b);
        else{
            fill_n(b,x+1,State{0,0});
            for(int q=0;q<=w;q++)if(a[q].s)for(int u=0;u<=n;u++){
                auto &z=b[q+(j+1)*u];
                if(z.s<cap)z.s=max(z.s,(uint8_t)kbound[a[q].s][row[n][u].s]);
            }
        }
        if(!deficit(j+1,left-n,x,n?divisor(factor,j+1):factor))return false;
    }
    return true;
}
}
extern "C" int nowrap(int h,int L,int n,int kernel,int q,int count,
                     const int* thresholds,const int* room,const int* skip){
    assert(h>=1&&h<=lim&&L>=1&&L<=ht&&n>=1&&n*L<W&&n<=L*h);
    assert(kernel>=1&&kernel<=h&&q>2*L);
    cap=h;span=L;
    prepare(h,thresholds);
    dp[0][0]={(uint8_t)kernel,0};
    allowedNodes=count;initialCount=n;needWrap=q;tolerance=room;quick=skip;
    return deficit(0,n,0,0);
}
