/* Independent of the branch search. Parse graph6 directly into the positive
   and negative edges of the claimed cut. Check all signed boundary sizes.
   Array space is reserved in the caller. */
typedef struct {
    int n, deg[15], pos[15], neg[15], margin[1<<15], total[1<<15];
} CutCheck;
static int prepare_cut(CutCheck *c,int n,const unsigned char *line,int p) {
    if(line[0]!=63+n || p<0 || p>=1<<n)return 0;
    c->n=n;
    for(int i=0;i<n;i++){
        c->pos[i]=c->neg[i]=0;
        for(int j=0;j<n;j++)if(j!=i){
            int a=i>j?i:j,b=i>j?j:i;
            int k=a*(a-1)/2+b;
            if ((line[1+k/6]-63)&(32>>(k%6))) {
                if(((p>>i)^(p>>j))&1) c->pos[i]|=1<<j;
                else c->neg[i]|=1<<j;
            }
        }
        c->deg[i]=__builtin_popcount(c->pos[i])+__builtin_popcount(c->neg[i]);
    }
    c->margin[0]=0;
    for(int i=0;i<n;i++){
        int l=1<<i;
        int d=__builtin_popcount(c->pos[i])-__builtin_popcount(c->neg[i]);
        for(int s=0;s<l;s++) {
            int delta=d-2*__builtin_popcount(c->pos[i]&s)+2*__builtin_popcount(c->neg[i]&s);
            c->margin[l+s]=c->margin[s]+delta;
            if(c->margin[l+s]<0)return 0;
        }
    }
    return 1;
}
static int check_cut(CutCheck *c,int *b,int pattern,int mask) {
    for(int j=0;j<c->n;j++){
        if((mask>>j)&1) {
            int target=((c->deg[j]+1)%2)+2*((pattern>>j)&1);
            if((b[j]-target)%4!=0)return 0;
        } else if((b[j]-c->deg[j])%2!=0)return 0;
    }
    c->total[0]=0;
    for(int i=0;i<c->n;i++){
        for(int s=0;s<(1<<i);s++){
            int a=s+(1<<i);
            int sum=c->total[s]+b[i];
            int bound=c->margin[a]+__builtin_popcount(a&mask);
            if(sum>bound||sum< -bound)return 0;
            c->total[a]=sum;
        }
    }
    return 1;
}
