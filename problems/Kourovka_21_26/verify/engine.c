/* Small groups, one at a time. C99 with no external header dependencies.
   All group and subgroup operations are exact. Not reentrant. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
#define N 1024
#define D 12
#define CHECK(t) do { if (!(t)) return -__LINE__; } while(0)
typedef unsigned short elt;
static elt T[N][N], inv[N], ord[N], n;
static elt work[N], alpha[N], powers[N], tmp[N], seen[N];

/* Normal words g_0^a0 ... g_{d-1}^a{d-1}, last digit fastest.
   rel[i][i] = g_i^q_i, rel[i][j] = [g_j,g_i] for j>i. */
API int pc(int size, int d, int *q, int *rel) {
  CHECK(size>0 && size<=N && d>0 && d<=D);
  n=size;
  int m=1, gen[D];
  T[0][0]=0;
  for (int i=d-1;i>=0;--i) {
    gen[i]=m;
    int r=q[i], c=rel[i*d+i];
    CHECK(r>=2 && m*r<=n && 0<=c && c<m);
    /* alpha = conjugation of the tail by g_i (right exponent).
       Check that the specified generator images extend to an automorphism. */
    alpha[0]=0;
    for (int j=d-1;j>i;--j) {
      int h=gen[j], w=rel[i*d+j];
      CHECK(0<=w && w<m);
      int im=T[h][w];
      for (int z=h;z<h*q[j];++z) alpha[z]=T[im][alpha[z-h]];
    }
    for (int z=0;z<m;z++) seen[z]=0;
    for (int z=0;z<m;z++) {
      CHECK(!seen[alpha[z]]);
      seen[alpha[z]]=1;
      for (int j=i+1;j<d;j++) {
        int h=gen[j];
        CHECK(alpha[T[z][h]]==T[alpha[z]][alpha[h]]);
      }
    }
    CHECK(alpha[c]==c);
    for (int z=0;z<m;z++) work[z]=z;
    for (int b=0;b<r;b++) {
      for (int a=0;a<r;a++) {
        if (a==0 && b==0) continue;
        int carry=a+b>=r, off=((a+b)%r)*m;
        for (int z=0;z<m;z++) {
          const elt *row=T[carry ? T[c][work[z]] : work[z]];
          elt *dst=T[a*m+z]+b*m;
          for (int u=0;u<m;u++) dst[u]=off+row[u];
        }
      }
      for (int z=0;z<m;z++) work[z]=alpha[work[z]];
    }
    for (int z=0;z<m;z++) CHECK(T[c][work[z]]==T[z][c]);
    m*=r;
  }
  CHECK(m==n);
  return 0;
}

/* Right Cayley graph of an explicitly enumerated permutation group.
   Its vertices are given in BFS order starting with the identity. */
API int cayley(int size, int d, elt *edges) {
  CHECK(size>0 && size<=N && d>0);
  n=size;
  for (int x=0;x<n;x++) T[x][0]=x;
  int cnt=1;
  for (int b=0;b<n;b++) {
    CHECK(b<cnt);
    for (int j=0;j<d;j++) {
      int y=edges[b*d+j];
      CHECK(y<n && y<=cnt);
      if (y==cnt) {
        cnt++;
        for (int x=0;x<n;x++) T[x][y]=edges[T[x][b]*d+j];
      }
    }
  }
  CHECK(cnt==n);
  return 0;
}

API int prepare(void) {
  for (int a=0;a<n;a++) {
    CHECK(T[0][a]==a && T[a][0]==a);
    int x=a, k=1, y=0;
    while (x) {
      CHECK(k<n);
      y=x; x=T[x][a]; k++;
    }
    CHECK(n%k==0 && T[a][y]==0);
    inv[a]=y; ord[a]=k;
  }
  return n;
}
static int conjugate_element(int g,int h) {return T[T[g][h]][inv[g]];}

/* Ascend via the normalizer of the current p-subgroup. */
API int sylow(int p, int target, elt *S, unsigned char *intersection) {
  CHECK(p>1 && target>1 && n%target==0);
  for (int x=0;x<n;x++) seen[x]=0;
  int a=1, d=0;
  S[0]=0; seen[0]=1;
  while (a<target) {
    int z;
    for (z=1;z<n;z++) if (!seen[z]) {
      int k=ord[z];
      while (k%p==0) k/=p;
      if (k!=1) continue;
      int j=0;
      while(j<d && seen[conjugate_element(z,powers[j])]) j++;
      if (j==d) break;
    }
    CHECK(z<n);
    powers[d++]=z;
    int b=a, w=z;
    while(!seen[w]) {
      CHECK(b+a<=target);
      for (int j=0;j<a;j++) S[b+j]=T[w][S[j]];
      b+=a;
      w=T[w][z];
    }
    for (int j=a;j<b;j++) {
      CHECK(!seen[S[j]]);
      seen[S[j]]=1;
    }
    a=b;
  }
  CHECK(a==target);
  for (int j=0;j<a;j++) for (int k=0;k<a;k++) CHECK(seen[T[S[j]][S[k]]]);
  /* h in g S g^{-1} iff g^{-1} h g in S. Pack to little-endian bits. */
  int w=(a+7)/8;
  for (int g=0;g<n;g++) {
    unsigned char *row=intersection+g*w;
    for (int k=0;k<w;k++) row[k]=0;
    for (int j=0;j<a;j++) if (seen[conjugate_element(inv[g],S[j])]) row[j/8]|=1u<<(j%8);
  }
  return 0;
}

/* For each distinct conjugate t S t^{-1}, return a representative t and
   the permutation g -> t^{-1} g t of the possible conjugators. */
API int all_conjugates(elt *S,int a,elt *reps,elt *perm) {
  for (int j=0;j<n;j++) {work[j]=0;seen[j]=0;}
  for (int j=0;j<a;j++) seen[S[j]]=1;
  int size=0;
  for (int t=0;t<n;t++) {
    int j=0;
    while (j<a && seen[conjugate_element(t,S[j])]) j++;
    if (j==a) tmp[size++]=t;
  }
  CHECK(size>=a && n%size==0);
  int count=0;
  for (int t=0;t<n;t++) if (!work[t]) {
    CHECK(count<n/size);
    reps[count]=t;
    for (int j=0;j<size;j++) work[T[t][tmp[j]]]=1;
    for (int x=0;x<n;x++) perm[count*n+x]=conjugate_element(inv[t],x);
    count++;
  }
  CHECK(count*size==n);
  return count;
}
API void get_table(elt *out) {
  for (int i=0;i<n;i++) for (int j=0;j<n;j++) out[i*n+j]=T[i][j];
}
