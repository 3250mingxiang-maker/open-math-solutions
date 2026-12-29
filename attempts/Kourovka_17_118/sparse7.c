/* Fast single-threaded kernel for the optional larger search19.py tests.
   Ints are exact. At most 20000 pivots contribute <= 36 each to a row entry.
   Windows: clang -O3 -shared -o sparse7.dll sparse7.c
   Linux:   cc -O3 -shared -fPIC -o sparse7.so sparse7.c */
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
#define WIDTH 20000
#define TERMS 50000000
static unsigned int nz[TERMS];
static int start[WIDTH],stop[WIDTH],row[WIDTH+1],rhs[WIDTH],last[WIDTH],n,rank,freepos;
static int inv[7]={0,1,4,5,2,3,6};
API int reset_matrix(int dim) {
    if(dim<1 || dim>WIDTH) return -1;
    n=dim; rank=freepos=0;
    for(int i=0;i<n;i++)start[i]=-1;
    return 0;
}
API int get_rank(void) {return rank;}
/* a row per input, with common indexing of the context. Return 0 on
   success or a one-based input number on contradiction, -1 on overflow. */
API int add_batch(int size, int m, const int *cols, const short *entries,
                  const int *target) {
    for(int t=0;t<m;t++){
        int lo=n,hi=-1;
        for(int r=0;r<size;r++) {
            int c=cols[r],v=entries[r*m+t];
            if(c<0 || c>=n || v<0 || v>=7)return -1;
            if(v){row[c]=v; if(lo>c)lo=c;if(hi<c)hi=c;}
        }
        int b=target[t],newp=-1;
        for(int j=lo;j<=hi;j++) {
            int z=row[j]%7; row[j]=0;
            if(!z)continue;
            if(start[j]<0) {
                if(freepos+n>TERMS)return -1;
                newp=j;
                int scale=inv[z];
                start[j]=freepos;
                rhs[j]=scale*(b%7)%7;last[j]=j;
                for(int k=j+1;k<=hi;k++) {
                    int v=(row[k]%7)*scale%7;
                    row[k]=0;
                    if(v){nz[freepos++]=8*k+v;last[j]=k;}
                }
                stop[j]=freepos; rank++; break;
            }
            int a=7-z;
            if(hi<last[j])hi=last[j];
            for(int u=start[j];u<stop[j];u++){
                unsigned w=nz[u];
                row[w>>3]+=a*(w&7);
            }
            b+=a*rhs[j];
        }
        if(newp<0 && b%7)return t+1;
    }
    return 0;
}
API void result_vector(int *out) {
    for(int j=n-1;j>=0;j--){
        if(start[j]<0){out[j]=0;continue;}
        int b=rhs[j];
        for(int u=start[j];u<stop[j];u++){
            unsigned w=nz[u];
            b+=(7-out[w>>3])*(w&7);
        }
        out[j]=b%7;
    }
}
