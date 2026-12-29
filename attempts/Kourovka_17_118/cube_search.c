/* Bounded-length search with signed generator symmetries. No external dependencies. */
extern int printf(const char*, ...);
extern int atoi(const char*);
typedef unsigned long long U;
typedef unsigned char B;
#define MAX 3000000
#define MASK 8388607
typedef struct { B w[32]; int prev,next; B off,len,m,n; } Node;
static Node s[MAX];
static int first[36],last[36], cnt;
static U table[MASK+1];
static U key(B *w, int n) {
  U best=~(U)0;
  for(int dir=-1;dir<=1;dir+=2)for(int t=0;t<n;t++) {
    B m[8]={0};int p=0,i=t; U f=0;
    for(int j=0;j<n;j++,i+=dir) {
      if(i<0)i+=n; if(i>=n)i-=n;
      int a=w[i]; if(!m[a]) { m[a]=p+1; m[a^1]=p+2; p+=2; }
      f=(f<<3)|(m[a]-1);
      if(f>(best>>(3*(n-j-1)))) { f=~(U)0; break; }
    }
    if(f<best) best=f;
  }
  return (best+982451653*n) ^ (0x8BED378AC3214EF1ull*n);
}
static void out(B*w,int n) { for(int i=0;i<n;i++) printf("%c","aAbBcCdD"[w[i]]); }
static void trace(int i) {
  if(s[i].prev) {trace(s[i].prev); printf("%d %d %d ",s[i].off,s[i].len,s[i].m);}
  out(s[i].w,s[i].n);printf("\n");
}
static int enqueue(B*w,int n,int prev,int off,int len,int m) {
  U h=key(w,n); int i=((h^(h>>32))*0x6852793482938517ull>>41)&MASK;
  while(table[i] && table[i]!=h)i=(i+1)&MASK;
  if(table[i]) return 0;
  table[i]=h; int z=++cnt;
  if(cnt>=MAX-1)return -1;
  Node*a=&s[z];
  a->prev=prev;a->off=off;a->len=len;a->m=m;a->n=n;
  for(int j=0;j<n;j++)a->w[j]=w[j];
  if(last[n])s[last[n]].next=z;else first[n]=z;
  last[n]=z;
  return 1;
}
int main(int argc,char**argv) {
  int cap=argc>=2?atoi(argv[1]):20;
  if(cap>21||cap<12)return 2;
  B start[12]={0,2,4,6,0,2,4,6,0,2,4,6};
  enqueue(start,12,0,0,0,0);
  for(int step=1;;step++) {
    int n=0;while(n<=cap&&!first[n])n++;
    if(n>cap){printf("unresolved: %d\n",cnt);return 0;}
    int q=first[n]; first[n]=s[q].next;if(!first[n])last[n]=0;
    B v[64],t[64];for(int i=0;i<n;i++)v[i]=v[n+i]=s[q].w[i];
    for(int k=0;k<n;k++) {
      B*a=v+k;
      int d[4]={0};
      for(int l=1;l<=n&&3*l<=n+cap;l++){
        int x=a[l-1];
        d[x/2]+=(x&1)?-1:1;
        if((a[0]^1)==x)continue;
        if(d[0]%3 && d[1]%3 && d[2]%3 && d[3]%3)continue;
        int m=l;
        while(m<3*l&&m<n&&a[m]==a[m%l])m++;
        if(n+3*l-2*m>cap)continue;
        int b=0,e=0;
        for(int i=3*l-1;i>=m;i--)t[e++]=a[i%l]^1;
        for(int i=m;i<n;i++){ if(e&&t[e-1]==(a[i]^1))e--;else t[e++]=a[i]; }
        while(e-b>=2 && t[b]==(t[e-1]^1)){b++;e--;}
        if(b==e){printf("found %d %d\n",cnt,step);trace(q); printf("%d %d %d done\n",k,l,m);return 0;}
        if(enqueue(t+b,e-b,q,k,l,m)<0){printf("limit %d\n",step);return 1;}
      }
    }
  }
}
