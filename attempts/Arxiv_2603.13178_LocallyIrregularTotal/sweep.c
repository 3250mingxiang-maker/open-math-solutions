/* Freestanding C99. All bits refer to simple unordered edges or vertices.
   Search only. The caller checks every output independently. */
typedef unsigned long long U;
typedef unsigned int W;
typedef unsigned char B;
int DllMain(void *mod, unsigned reason, void *p) { return 1; }
enum { MAXN=10, MAXM=45 };
typedef struct {
  int n,m;
  int u[MAXM],v[MAXM],idx[MAXM],deg[MAXN];
  W nb[MAXN];
  U inc[MAXN];
} Graph;

static inline int pc(U x) { return __builtin_popcountll(x); }

/* Relational constraints on the vertex bits.  force[t] lists all
   implications of the literal "vertex t%10 has colour t/10". */
static int extend(W *force,W decided,W all) {
  if (((decided | (decided>>10)) & all)==all) return decided>>10;
  int i=__builtin_ctz(all & ~(decided | (decided>>10)));
  for (int a=i;a<=i+10;a+=10) {
    W q=1u<<a, s=decided;
    while(q) {
      int j=__builtin_ctz(q);
      s |= 1u<<j;
      if((s & (s>>10))!=0) break;
      q=((q & (q-1)) | force[j]) & ~s;
    }
    if(q) continue;
    int ans=extend(force,s,all);
    if(ans>=0) return ans;
  }
  return -1;
}

static int finish(const Graph *g,U red) {
  int r[MAXN];
  W f[20];
  for(int i=0;i<20;i++) f[i]=0;
  for(int i=0;i<g->n;i++) r[i]=pc(red & g->inc[i]);
  for(int e=0;e<g->m;e++) {
    int a=g->u[e],b=g->v[e],c=(red>>e)&1;
    int d=r[a]-r[b]-(c?0:g->deg[a]-g->deg[b]);
    // For blue, use red count minus degree, so the same vertex bit works.
    if(d==0) {
      f[a]|=1u<<(b+10); f[b]|=1u<<(a+10);
      f[a+10]|=1u<<b; f[b+10]|=1u<<a;
    } else if (d==1) {
      f[a]|=1u<<b; f[b+10]|=1u<<(a+10);
    } else if (d==-1) {
      f[b]|=1u<<a; f[a+10]|=1u<<(b+10);
    }
  }
  return extend(f,0,(1u<<g->n)-1);
}

static U pack(const Graph *g, U red, int bits) {
  U ans=(U)bits<<45;
  while (red) {
    ans |= (U)1 << g->idx[__builtin_ctzll(red)];
    red &= red-1;
  }
  return ans;
}
static U search(const Graph *g, U seed, int budget) {
  int bits=finish(g,0);
  if(bits>=0) return pack(g,0,bits);
  for(int e=0;e<g->m;e++) {
    U red=(U)1<<e;
    bits=finish(g,red);
    if(bits>=0) return pack(g,red,bits);
  }
  // Threshold graphs from permutations. Try many independent vertex orders.
  B p[MAXN];
  for(int i=0;i<g->n;i++) p[i]=i;
  for(int t=0;t<budget;t++) {
    for(int i=g->n-1;i>0;i--) {
      seed^=seed<<13; seed^=seed>>7; seed^=seed<<17;
      int j=(int)((W)seed % (i+1));
      B tmp=p[i];p[i]=p[j];p[j]=tmp;
    }
    int cutoff=g->n+(t%5)-1;
    U red=0;
    for(int e=0;e<g->m;e++)
      red |= (U)(p[g->u[e]]+p[g->v[e]]>=cutoff)<<e;
    bits=finish(g,red);
    if(bits>=0) return pack(g,red,bits);
  }
  return ~(U)0;
}

__declspec(dllexport) void sweep(int n,int rows,const B *data,int stride,U *out,int budget) {
  for(int h=0;h<rows;h++,data+=stride) {
    Graph g;
    g.n=n;g.m=0;
    for(int j=0;j<n;j++) g.deg[j]=g.inc[j]=0;
    int idx=0; U seed=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++,idx++) {
      int hit=((data[1+idx/6]-63)>>(5-idx%6)) & 1;
      if(!hit) continue;
      seed |= (U)1<<idx;
      int e=g.m++;
      g.u[e]=i;g.v[e]=j;g.idx[e]=idx;
      g.inc[i]|=(U)1<<e; g.inc[j]|=(U)1<<e;
      g.deg[i]++;g.deg[j]++;
    }
    out[h]=search(&g,seed+14338271,budget);
  }
}
