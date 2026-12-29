/* Test existence of integral b(S) in the signed cut inequalities. */
typedef unsigned int W;
typedef unsigned char B;
enum { N=15 };
#include "check_cut.h"
int DllMain(void *mod,unsigned type,void *p){return 1;}
typedef struct {
    int n,p,M;
    int adj[N],perm[N],result[N],idx[1<<N];
    signed char cut[1<<N],sum[1<<N];
    int mod4,res[N],extra;
    CutCheck checker;
} Work;
static int solve(Work *w,int i,int free_sign) {
    if(i==w->n) return 1;
    int j=w->perm[i],size=1<<i;
    int m=w->M-w->cut[w->p^(1<<j)]+((w->extra>>j)&1);
    int lower=-m, upper=m;
    for(int mask=1;mask<size;mask++) {
        int r=w->M-w->cut[w->idx[mask+size]]+__builtin_popcount(w->extra&(w->idx[mask+size]^w->p));
        int x=w->sum[mask];
        if(lower< -r-x)lower=-r-x;
        if(upper> r-x)upper=r-x;
        if(lower>upper)return 0;
    }
    if(free_sign && lower<0) lower=0;
    int a=lower>0?lower:(upper<0?-upper:0);
    if((a^m)&1)a++;
    for(;a<=m;a+=2) {
        for(int b=a; b>=-a; b-=2*a+(!a)) {
            if(b<lower||b>upper)continue;
            if(((w->extra>>j)&1) && ((b-w->res[j])&3))continue;
            w->result[j]=b;
            if(i+1==w->n)return 1;
            for(int mask=0;mask<size;mask++)w->sum[mask+size]=w->sum[mask]+b;
            if(solve(w,i+1,free_sign&&!a))return 1;
        }
    }
    return 0;
}
#ifdef ROOTED
/* Try allowing the +1 vertex slack only on D. For each prescribed
   congruence on D, the other entries only need to have degree parity. */
static int allow_set(Work *w,int D){
    w->extra=D;
    for(int r=D;;r=(r-1)&D) {
        for(int j=0;j<w->n;j++)w->res[j]=((__builtin_popcount(w->adj[j])+1)&1)+2*((r>>j)&1);
        if(!solve(w,0,0))return 0;
        if(!check_cut(&w->checker,w->result,r,D))return -1;
        if(!r)break;
    }
    return 1;
}
#endif
__declspec(dllexport) int test(Work *w,int n,const B*rows,int count,int stride,int* result) {
    for(int h=0;h<count;h++,rows+=stride) {
        w->n=n;
        for(int j=0;j<n;j++)w->adj[j]=0;
        int k=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
            if(((rows[1+k/6]-63)>>(5-k%6))&1){
                w->adj[j]|=1<<i;w->adj[i]|=1<<j;
            }
        w->cut[0]=0;w->M=w->p=0;
        for(int mask=1;mask<(1<<n);mask++){
            int j=__builtin_ctz(mask),a=w->adj[j];
            int c=w->cut[mask&(mask-1)]+__builtin_popcount(a)-2*__builtin_popcount(a&mask);
            w->cut[mask]=c;
            if(c>w->M){w->M=c; w->p=mask;}
        }
        w->sum[0]=0;w->idx[0]=w->p;
        for(int i=0;i<n;i++){
            int j=i;
            while(j>0&&w->cut[w->p^(1<<w->perm[j-1])]<w->cut[w->p^(1<<i)]){
                w->perm[j]=w->perm[j-1];j--;
            }
            w->perm[j]=i;
        }
        for(int i=0;i<n;i++)
            for(int a=0;a<(1<<i);a++)w->idx[a+(1<<i)]=w->idx[a]^(1<<w->perm[i]);
#ifdef TRIM
        int active=0;
        for (int j=0;j<n;j++) {
            if (w->adj[j] & ((w->p>>j)&1 ? w->p : ~w->p))
                w->perm[active++]=j;
            w->result[j]=0;
        }
        w->n=active;
        for(int i=0;i<active;i++)
            for(int a=0;a<(1<<i);a++)w->idx[a+(1<<i)]=w->idx[a]^(1<<w->perm[i]);
#endif
        if(!prepare_cut(&w->checker,n,rows,w->p))return -2;
        w->mod4=0;w->extra=0;
        if(!solve(w,0,1)){
#ifdef ROOTED
            int todo=(1<<n)-1,seen=0,lim=0;
            for(int k=2;k<n && todo;k++){
                for(int D=1;D<(1<<n)-1 && todo;D++) {
                    if((D&todo)==todo || __builtin_popcount(D)!=k)continue;
                    int ok=allow_set(w,D);
                    if(ok<0)return -5;
                    if(ok){todo&=D;lim=k;seen++;}
                }
            }
            if(todo){result[h*n]=todo;return h;}
            w->result[0]=99;w->result[1]=lim;w->result[2]=seen;
#elif defined(ALLRES)
            w->mod4=1;
            w->extra=(1<<n)-1;
            for(int r=0;r<(1<<n);r++){
                for(int j=0;j<n;j++)w->res[j]=((__builtin_popcount(w->adj[j])+1)&1)+2*((r>>j)&1);
                if(!solve(w,0,0)){
                    result[h*n]=r;
                    return h;
                }
                if(!check_cut(&w->checker,w->result,r,w->extra))return -3;
            }
            w->result[0]=99;
#else
            return h;
#endif
        } else {
#ifndef TRIM
            if(!check_cut(&w->checker,w->result,0,0))return -4;
#endif
        }
        for(int i=0;i<n;i++) result[h*n+i]=w->result[i];
    }
    return -1;
}
