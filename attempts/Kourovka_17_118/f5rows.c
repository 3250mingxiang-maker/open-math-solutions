/* Exact single-threaded F_5 linear algebra for lie5.py. No external libraries.
   Callers check the dimensions and provide row-major arrays. Inputs are residues.
   For an accumulator, 4 + 4095*16 < 65536, also in back substitution. */
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned char B;
typedef unsigned short S;
_Static_assert(sizeof(B)==1 && sizeof(S)==2, "need byte and two-byte unsigned integers");
static const B inverse[5] = {0,1,3,2,4};

static void plus(S *restrict d, const B *restrict a, int m, int scale) {
    for (int i=0;i<m;i++) d[i] += scale*a[i];
}

API void product5(int m, int k, int n, const B *a, const B *b, B *c) {
    S v[4096];
    for (int r=0;r<m;r++,a+=k,c+=n) {
        for (int i=0;i<n;i++) v[i]=0;
        for (int j=0;j<k;j++) if (a[j]) plus(v,b+j*n,n,a[j]);
        for (int i=0;i<n;i++) c[i]=v[i]%5;
    }
}

/* e is n by n, initially zero. Nonzero diagonal means an occupied pivot.
   The return value is the number of pivots added. */
API int insert5(int m, int n, const B *a, B *e, int *pivots) {
    S v[4096];
    int rank=0;
    for (int r=0;r<m;r++,a+=n) {
        pivots[r]=-1;
        for (int i=0;i<n;i++) v[i]=a[i];
        for (int j=0;j<n;j++) {
            int z=v[j]%5;
            if (!z) continue;
            B *b=e+j*n;
            if (!b[j]) {
                int t=inverse[z];
                for (int i=j;i<n;i++) b[i]=((int)v[i]*t)%5;
                rank++;
                pivots[r]=j;
                break;
            }
            plus(v+j+1,b+j+1,n-j-1,5-z);
        }
    }
    return rank;
}

/* Express the n raw columns in the d nonpivot columns. */
API int rules5(int n, int d, const B *e, B *out) {
    S v[4096];
    int next=d;
    for (int j=n-1;j>=0;j--) {
        const B *a=e+j*n;
        if (!a[j]) {
            if (next==0) return -1;
            out[j*d+(--next)]=1;
        } else {
            if (a[j]!=1) return -1;
            for (int i=0;i<d;i++) v[i]=0;
            for (int h=j+1;h<n;h++) if (a[h]) plus(v,out+h*d,d,5-a[h]);
            for (int i=0;i<d;i++) out[j*d+i]=v[i]%5;
        }
    }
    return next;
}
