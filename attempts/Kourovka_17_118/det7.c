/* F_7 search in reversal-even sums of products of 3 x 3 determinants. */
typedef unsigned char B;
typedef unsigned int U;
typedef unsigned short H;
typedef signed short S;
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void*);
extern void *memset(void*,int,unsigned long long);
extern void *memcpy(void*,const void*,unsigned long long);
extern int printf(const char*,...);
#define API __declspec(dllexport)
#define M 19683
#define N 2858856
#define MAX 32766
static U pw[19],base[M],mult[M],off[6][M],rev[M],nc[N+1];
static S *links;
static int dim;
static const B perm[6][3]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{1,0,2},{2,1,0}};
static inline U id(U w){return base[w/M]+off[mult[w/M]][w%M];}
static inline U reflect(U w){return rev[w%M]*M+rev[w/M];}
static int initialized=0;
API int init(void){
  if(initialized)return N;
  U rank[M],size[10][10]={0},counts[M][3]={0},T=0;
  pw[0]=1;for(int i=1;i<=18;i++)pw[i]=pw[i-1]*3;
  for(int i=0;i<M;i++){
    int z=i;for(int j=0;j<9;j++){counts[i][z%3]++;rev[i]=3*rev[i]+z%3;z/=3;}
    rank[i]=size[counts[i][0]][counts[i][1]]++;
  }
  for(int i=0;i<M;i++){
    U min=M;
    for(int k=0;k<6;k++){
      U z=0;
      for(int j=0;j<9;j++)z+=pw[j]*perm[k][(i/pw[j])%3];
      off[k][i]=rank[z];if(z<min){min=z;mult[i]=k;}
    }
    if(min<i)base[i]=base[min];
    else if(counts[i][0]<=6 && counts[i][1]<=6 && counts[i][2]<=6){
      base[i]=T;T+=size[6-counts[i][0]][6-counts[i][1]];
    }
  }
  initialized=1;return T;
}
static U part[6][6],ptr[N+1];
/* Assign the first triple a fixed orientation. The remaining orientations
   describe the words up to simultaneous relabelling, which has sign^6. */
static void build(int d,int i,U w,int s,int pass){
  if(i==6){
    U a=id(w),b=id(reflect(w));
    if(pass){links[ptr[a]++]=s*d;links[ptr[b]++]=s*d;}
    else{nc[a+1]++;nc[b+1]++;}
    return;
  }
  for(int h=0;h<(i?6:1);h++)build(d,i+1,w+part[i][h],h>=3?-s:s,pass);
}
API int make(int D,const B *tabs){
  if(init()!=N||D>MAX||D<1)return -1;
  dim=D;memset(nc,0,sizeof nc);
  if(links)free(links);
  links=calloc(15552ull*D,sizeof(S));if(!links)return -2;
  for(int pass=0;pass<2;pass++){
    for(int a=0;a<D;a++){
      const B *t=tabs+a*18;
      for(int i=0;i<6;i++)for(int h=0;h<6;h++)
        part[i][h]=pw[t[3*i]]*perm[h][0]+pw[t[3*i+1]]*perm[h][1]+pw[t[3*i+2]]*perm[h][2];
      build(a+1,0,0,1,pass);
    }
    if(!pass){
      for(int i=0;i<N;i++)nc[i+1]+=nc[i];
      if(nc[N]!=15552u*D)return -3;
      memcpy(ptr,nc,sizeof nc);
    }
  }
  for(int i=0;i<N;i++)if(ptr[i]!=nc[i+1])return -4;
  return dim;
}
API void combine(const B *z,B *v){
  for(int j=0;j<N;j++){
    int t=0;
    for(U i=nc[j];i<nc[j+1];i++){int a=links[i];t+=a<0?-z[-a-1]:z[a-1];}
    v[j]=(7+(t%7))%7;
  }
}
static int acc[MAX+2];
static inline void scatter(U j,int c){
  for(U i=nc[j];i<nc[j+1];i++){
    int a=links[i];acc[a<0?-a:a]+=a<0?-c:c;
  }
}
static void flush(B *dest){
  for(int i=1;i<=dim;i++){dest[i-1]=(7+(acc[i]%7))%7;acc[i]=0;}
}
static const U *code[6];
static int wlen[6],sz[6];
static const B *co[6];
static int duplicates[6];
static int suffixPow;
static U suffix;
static int ar[N],touched[N];
static int nt;
static void sym(int mask,U w,int c){
  if(!mask){
    U a=id(w*suffixPow+suffix);
    if(!ar[a])touched[nt++]=a;
    ar[a]+=c;
    return;
  }
  for(int j=0;j<6;j++)if((mask>>j&1)&&!(mask&duplicates[j])){
    for(int i=0;i<sz[j];i++)
      sym(mask^(1<<j),w*wlen[j]+code[j][i],c*co[j][i]%7);
  }
}
static int load(const U *meta,const U *word,const B *val){
  for(int j=0;j<6;j++){
    wlen[j]=pw[meta[3*j]];sz[j]=meta[3*j+1];duplicates[j]=meta[3*j+2];
    code[j]=word;co[j]=val;word+=sz[j];val+=sz[j];
  }
  suffixPow=pw[meta[18]];suffix=meta[19];nt=0;
  sym(63,0,1);
  return (int)(val-co[0]);
}
API int runs(int m,const U *meta,const U *word,const B *val,B *out,const B *test){
  for(int i=0;i<m;i++,meta+=20){
    int k=load(meta,word,val);
    word+=k;val+=k;
    int t=0;
    for(int j=0;j<nt;j++){
      int a=touched[j],c=ar[a]%7;ar[a]=0;
      if(c){
        if(test)t+=c*test[a];
        else scatter(a,c);
      }
    }
    if(test)*out++=t%7;
    else {flush(out);out+=dim;}
  }
  return 0;
}
/* Norm target for X^6 Y^6 Z^6. Running g^j with exponential parameters.
   For a fixed word the coefficient is the sum over weakly increasing runs
   partitioned into j (possibly empty) consecutive pieces. */
static const int invf[7]={1,1,4,6,5,1,6};
static int target(U w){
  int a[18],v[19]={1},r[18];
  for(int i=17;i>=0;i--){a[i]=w%3;w/=3;}
  for(int i=0;i<18;i++)r[i]=(i&&a[i]==a[i-1]?r[i-1]+1:1);
  int s=0;
  for(int iter=0;iter<6;iter++){
    for(int l=0;l<3;l++)for(int i=17;i>=0;i--)if(a[i]==l){
      int b=v[i+1];
      for(int j=1;j<=r[i];j++)b+=invf[j]*v[i+1-j];
      v[i+1]=b%7;
    }
    s+=v[18];
  }
  return s%7;
}
static int targetAr[N];
static void fillT(int a,int b,int c,U w){
  if(a+b+c==0){targetAr[id(w)]+=target(w);return;}
  if(a)fillT(a-1,b,c,3*w);
  if(b)fillT(a,b-1,c,3*w+1);
  if(c)fillT(a,b,c-1,3*w+2);
}
static int haveT=0;
API int goal(B *out,const B *test){
  if(!haveT){fillT(6,6,6,0);haveT=1;}
  int sum=0;
  for(int a=0;a<N;a++)if(targetAr[a]%7){
    if(test)sum+=targetAr[a]%7*test[a];
    else scatter(a,targetAr[a]%7);
  }
  if(!test)flush(out);
  return sum%7;
}
API void oth(int n,const U *a,const B *c,B *out,const B *test){
  int t=0;
  for(int i=0;i<n;i++)if(c[i]){
    int j=id(a[i]);
    if(test)t+=c[i]*test[j];else scatter(j,c[i]);
  }
  if(!test)flush(out);else *out=t%7;
}

API int echelon(int m,int n,B *e,const B *x,int *piv){
  static const int inv[7]={0,1,4,5,2,3,6};
  if(n>MAX||n<=0)return -1;
  U v[MAX+2];int total=0;
  for(int r=0;r<m;r++,x+=n){
    for(int j=0;j<n;j++)v[j]=x[j];
    if(piv)piv[r]=-1;
    for(int i=0;i<n;i++){
      int a=v[i]%7;if(!a)continue;
      B *b=e+(long long)i*n;
      if(!b[i]){
        for(int k=i;k<n;k++)b[k]=(v[k]*inv[a])%7;
        total++;if(piv)piv[r]=i;
        break;
      }
      for(int k=i+1;k<n;k++)v[k]+=(7-a)*b[k];
    }
  }
  return total;
}
