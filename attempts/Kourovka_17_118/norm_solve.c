/* Single-threaded exact solver in homogeneous exponential coordinates for p <= 7.
   Build with a C compiler, e.g. clang -O3 -o norm_solve norm_solve.c
   Usage: norm_solve 7 > norm7_top.json
   Diagnostics on stderr are avoided so the small Lean-bundled C toolchain also works. */
extern int printf(const char*, ...);
extern int atoi(const char*);
typedef unsigned char F;
#define WORDS 3500
#define DIM 930
static int p,q,n,code[WORDS],ix[16384],len[WORDS],xs[WORDS],ys[WORDS];
static int head,tail;
static int cols[7][7],col[WORDS],id[7][7][DIM];
static F norm[WORDS][WORDS],fact[8];
static F basis[7][7][DIM][DIM+1],row[DIM+1],sol[DIM+1];
static int rank[7][7];
static int inv(int t) { for(int i=1;i<p;i++)if(t*i%p==1)return i; return 0; }
static void setup(void) {
  for(int a=1;a<(2<<(q+q));a++){
    int x=0,y=0;
    for(int z=a;z>1;z>>=1)if(z&1)y++;else x++;
    if(x>q||y>q)continue;
    code[n]=a;ix[a]=n;len[n]=x+y;xs[n]=x;ys[n]=y;
    col[n]=cols[x][y]++;id[x][y][col[n]]=n;n++;
  }
  fact[0]=1;
  for(int i=1;i<=q;i++)fact[i]=fact[i-1]*inv(i)%p;
  int size=cols[q][q],j=0;
  for(int i=0;i<size;i++){
    int a=id[q][q][i],c=code[a];
    if((c>>(2*q-head))==(1<<head) && (c&((1<<tail)-1))==((1<<tail)-1)){
      int b=id[q][q][j]; id[q][q][i]=b;col[b]=i;id[q][q][j]=a;col[a]=j++;
    }
  }
}
static void norms(void) {
  int endings[2][WORDS],nend[2]={0},runs[WORDS];
  for(int j=n-1;j>0;j--){
    int k=code[j],a=k&1,r=0;
    endings[a][nend[a]++]=j;
    while(k>1&&(k&1)==a){r++;k>>=1;}
    runs[j]=r;
  }
  for(int w=1;w<n;w++){
    F v[WORDS]={1};
    for(int r=1;r<p;r++) {
      for(int b=len[w]-1;b>=0;b--) {
        int a=(code[w]>>b)&1;
        for(int l=0;l<nend[a];l++){
          int j=endings[a][l],s=v[j];
          for(int k=1;k<=runs[j];k++)s+=fact[k]*v[ix[code[j]>>k]];
          v[j]=s%p;
        }
      }
      for(int j=1;j<n;j++)norm[w][j]+=v[j];
    }
    for(int j=1;j<n;j++)norm[w][j]%=p;
  }
}
static int addrow(int x,int y) {
  int m=cols[x][y];
  for(int j=0;j<m;j++) if(row[j]) {
    F *b=basis[x][y][j]; int a=row[j];
    if(!b[j]) {
      a=inv(a);
      for(int k=j;k<=m;k++)b[k]=row[k]*a%p;
      rank[x][y]++;
      return 1;
    }
    for(int k=j;k<=m;k++)row[k]=(row[k]+(p-a)*b[k])%p;
  }
  return row[m] ? -1:0;
}
static int solve(void) {
  for(int d=q;d<=2*q;d++) for(int x=d-q;x<=q;x++){
    int y=d-x,m=cols[x][y];
    for(int a=0;a<2;a++){
      int i=x-!a,j=y-a;if(i<0||j<0)continue;
      int h=cols[i][j];
      for(int b=0;b<h;b++) if(basis[i][j][b][b]) for(int side=0;side<2;side++){
        for(int z=0;z<=m;z++)row[z]=0;
        for(int z=b;z<h;z++){
          int c=code[id[i][j][z]];
          int t=side ? 2*c+a : c+((1+a)<<(d-1));
          row[col[ix[t]]]=basis[i][j][b][z];
        }
        if(addrow(x,y)<0)return 0;
      }
    }
    for(int w=1;w<n;w++){
      /* This restriction can be used because the symbol of an input letter
         has strictly positive degree in that same letter. */
      if(xs[w]>x||ys[w]>y)continue;
      for(int k=0;k<m;k++)row[k]=norm[w][id[x][y][k]];
      row[m]=(d==2*q && xs[w] && ys[w])?1:0;
      if(addrow(x,y)<0)return 0;
    }
  }
  return 1;
}
int main(int argc,char**argv) {
  p=argc>1?atoi(argv[1]):7;
  if(p!=2 && p!=3 && p!=5 && p!=7)return 2;
  q=p-1;head=argc>2?atoi(argv[2]):0;tail=argc>3?atoi(argv[3]):0;
  if(head<0 || head>q || tail<0 || tail>q)return 2;
  setup();norms();
  if(!solve()){printf("inconsistent for p=%d\n",p);return 1;}
  int m=cols[q][q],num=0;
  for(int i=m-1;i>=0;i--)if(basis[q][q][i][i]){
    F *b=basis[q][q][i];int s=b[m];
    for(int j=i+1;j<m;j++)s+=b[j]*(p-sol[j]);
    sol[i]=s%p;
  }
  printf("{\n\"p\": %d, \"rank\": %d, \"coefficients\": {",p,rank[q][q]);
  for(int i=0;i<m;i++)if(sol[i]){
    int t=code[id[q][q][i]];
    printf("%s\n  \"",num++?",":"");
    for(int b=2*q-1;b>=0;b--)printf("%c",((t>>b)&1)?'y':'x');
    printf("\": %d",sol[i]);
  }
  printf("\n}}\n");
  return 0;
}
