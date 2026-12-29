/* Second replay, with a different basis and recurrence. Each word is an
   unordered partition of eighteen positions into three sets of size six.
   No functions or tables from the solver or the first audit are used. */
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned int U;
typedef unsigned char F;
_Static_assert(sizeof(U)==4 && sizeof(F)==1,"integer sizes");
#define N 2858856u
#define ALL 262143u
static U label[ALL+1],seedA[N],seedB[N],adj[17][N],map[N];
static F f[N],work[20][N],last[19][N],sum[19][N];
static int weight(U w){
    int n=0;while(w){n++;w&=w-1;}return n;
}
static inline U compress(U b,U bits){
#if defined(__BMI2__)
    return __builtin_ia32_pext_si(b,bits);
#else
    U t=1,r=0;
    while(bits){
        if(b&(bits&-bits))r|=t;
        t<<=1;bits&=bits-1;
    }
    return r;
#endif
}
static inline U code(U a,U b){
    /* The set containing 0 comes first. Of the remaining two,
       the one containing the first unused position comes second. */
    U c=ALL^a^b;
    if(b&1){b=a;a=ALL^b^c;}
    else if(c&1)a=c;
    U u=ALL^a;
    if(!(b&(u&-u)))b=u^b;
    return label[a]*462u+label[compress(b,u)];
}
static inline U sw(U w,int i){
    U d=((w>>i)^(w>>(i+1)))&1;
    return w^(d*(3u<<i));
}
static U A[6188],B[462];
API int prepare(void){
    int r=0,s=0;
    for(U w=1;w<=ALL;w+=2)if(weight(w)==6){
        label[w]=r;A[r++]=w;
        if(w<(1u<<12))B[s++]=w;
    }
    if(r!=6188||s!=462)return -1;
    for(U p=0;p<N;p++){
        U x=A[p/462],y=0,v=B[p%462];
        for(int i=0;i<18;i++)if(!((x>>i)&1)){y|=(v&1)<<i;v>>=1;}
        if(v||code(x,y)!=p||code(y,x)!=p||code(ALL^x^y,x)!=p)return -2;
        seedA[p]=x;seedB[p]=y;
    }
    for(int i=0;i<17;i++){
        for(U p=0;p<N;p++)adj[i][p]=code(sw(seedA[p],i),sw(seedB[p],i));
        for(U p=0;p<N;p++)if(adj[i][p]>=N||adj[i][adj[i][p]]!=p)return -3;
    }
    return N;
}
static U refl(U x){
    U z=0;
    for(int j=0;j<18;j++)z=2*z+((x>>j)&1);
    return z;
}
API int unpack(int n,const F *d){
    for(int e=0;e<n;e++,d+=19){
        U bit[18],mask=0;
        for(int i=0;i<18;i++){
            if(d[i]>17)return -1;
            bit[i]=1u<<d[i];
            mask|=bit[i];
        }
        if(mask!=ALL||d[18]<1||d[18]>6)return -2;
        /* Fix the colors of the first triple, then vary the other five.
           This takes exactly one representative of each relabelling orbit. */
        for(int h=0;h<7776;h++){
            int v=h,sg=d[18];U x=bit[0],y=bit[1];
            for(int i=3;i<18;i+=3){
                int j=v%3;v/=3;
                int k=v%2;v/=2;
                x|=bit[i+j];y|=bit[i+(j+1+k)%3];
                if(k)sg=-sg;
            }
            U p=code(x,y),q=code(refl(x),refl(y));
            f[p]=(f[p]+7+sg)%7;f[q]=(f[q]+7+sg)%7;
        }
    }
    int c=0;for(U p=0;p<N;p++)c+=f[p]!=0;
    return c;
}
/* For every window beginning at offset L compute all the stable sorts by
   1 through 6 colors, allowing unused colors. Accumulate their sum mod 7. */
API int window(int L,U *bad){
    if(L<0||L>12)return -1;
    int n=18-L;
    for(int j=0;j<=n;j++)for(U p=0;p<N;p++)last[j][p]=sum[j][p]=f[p];
    for(int h=2;h<=6;h++){
        F *x[19],*tmp=work[19];
        for(int j=0;j<=n;j++){
            x[j]=work[j];
            for(U p=0;p<N;p++)x[j][p]=last[j][p];
        }
        for(int t=0;t<n;t++){
            /* Left-to-right merge of the old colors and the new last color.
               x[r] has r unprocessed old-color positions remaining.
               At r=0 the unprocessed positions are all of the last color. */
            for(U p=0;p<N;p++){
                x[0][p]=(x[0][p]+x[1][p])%7;
                last[t+1][p]=x[0][p];
                sum[t+1][p]+=x[0][p];
                map[p]=p;
            }
            for(int r=1;r<n-t;r++){
                const U *move=adj[L+t+r-1];
                for(U p=0;p<N;p++){
                    U q=map[p]=move[map[p]];
                    tmp[p]=(x[r+1][p]+x[r][q])%7;
                }
                F *z=x[r];x[r]=tmp;tmp=z;
            }
        }
    }
    int ok=0;
    for(int j=1;j<=n;j++){
        U e=0,want=j==18?6:0;
        for(U p=0;p<N;p++)e+=(sum[j][p]%7!=want);
        bad[j]=e;if(!e)ok++;
    }
    return ok;
}
