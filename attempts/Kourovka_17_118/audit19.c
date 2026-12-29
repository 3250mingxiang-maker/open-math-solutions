/* Standalone replay kernel. No determinant identities or quotient bases
   are used in the test. Evaluate the ordered-block operators on every
   word with six occurrences of each symbol. Words use two bits per slot,
   with position 0 in the low bits. Build as a shared library for audit19.py.
   Only the C standard memory allocation functions are required. */
typedef unsigned char byte;
typedef unsigned int u32;
typedef unsigned long long u64;
extern void *calloc(u64,u64);
extern void free(void *);
extern void *memcpy(void *,const void *,u64);
extern void *memset(void *,int,u64);
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
_Static_assert(sizeof(u32)==4 && sizeof(byte)==1 && sizeof(u64)==8,"integer sizes");
#define W 17153136u
#define M (1u<<18)
static u32 low[M],high[M];
static u64 *words;
static byte *buf[40];
static int state;
static u32 filled;
static inline u32 rankof(u64 w){return high[w>>18]+low[w&(M-1)];}
static int list(int n,int a,int b,int c,u64 w){
    if(n==0){
        if(filled>=W||rankof(w)!=filled)return 0;
        words[filled++]=w;
        return 1;
    }
    if(a&&!list(n-1,a-1,b,c,4*w))return 0;
    if(b&&!list(n-1,a,b-1,c,4*w+1))return 0;
    if(c&&!list(n-1,a,b,c-1,4*w+2))return 0;
    return 1;
}
API int setup19(void){
    if(state)return -1;
    u32 count[10][10]={{0}};
    int n=0;
    for(int r=0;r<2;r++)for(u32 w=0;w<M;w++){
        int a[4]={0};
        for(int j=0;j<9;j++)a[(w>>(2*j))&3]++;
        if(a[3]||a[0]>6||a[1]>6||a[2]>6)continue;
        if(r==0)low[w]=count[a[0]][a[1]]++;
        else{high[w]=n;n+=count[6-a[0]][6-a[1]];}
    }
    if(n!=W)return -2;
    words=calloc(W,sizeof(u64));
    if(!words||!list(18,6,6,6,0))return -3;
    if(filled!=W)return -4;
    for(int i=0;i<40;i++){
        buf[i]=calloc(W,sizeof(byte));
        if(!buf[i])return -5;
    }
    state=1;
    return n;
}
static u64 factor[6][6];
static void expand(int pos,u64 w,int t){
    if(pos==6){
        u32 j=rankof(w);
        buf[0][j]=(buf[0][j]+t)%7;
    }else{
        for(int i=0;i<6;i++)expand(pos+1,w|factor[pos][i],i<3?t:7-t);
    }
}
API int load19(int n,const byte *data){
    if(state!=1 || n<=0)return -1;
    for(int i=0;i<n;i++,data+=19){
        u32 seen=0;
        for(int j=0;j<18;j++){
            if(data[j]>=18)return -2;
            seen|=1u<<data[j];
        }
        if(seen!=M-1 || !data[18] || data[18]>6)return -3;
        for(int r=0;r<2;r++){
            for(int j=0;j<6;j++){
                u64 a[3];
                for(int l=0;l<3;l++){
                    int k=data[3*j+l];
                    a[l]=1ull<<(2*(r?17-k:k));
                }
                for(int l=0;l<3;l++){
                    factor[j][l]=a[l]+2*a[(l+1)%3];
                    factor[j][l+3]=2*a[l]+a[(l+1)%3];
                }
            }
            expand(0,0,data[18]);
        }
    }
    int nnz=0;
    for(u32 j=0;j<W;j++)nnz+=buf[0][j]!=0;
    /* For one nonempty ordered block the ordered word is unchanged. */
    for(int j=1;j<=18;j++)memcpy(buf[j],buf[0],W);
    state=2;
    return nnz;
}
/* If the last (newly appended) member of the last block has s letters
   following it, move that letter to slot i. Slots are numbered from 0.
   Consume the old vector only at this permutation and write into a
   different buffer. */
static void addshift(byte *restrict dst,const byte *restrict old,const byte *restrict prev,int i,int s){
    if(!s){
        for(u32 j=0;j<W;j++)dst[j]=(old[j]+prev[j])%7;
        return;
    }
    int from=2*(i-s),to=2*i;
    u64 lo=(1ull<<from)-1, hi=~((4ull<<to)-1);
    u64 mid=((1ull<<to)-1)^lo;
    for(u32 j=0;j<W;j++){
        u64 w=words[j];
        u64 v=(w&(lo|hi)) | ((w>>2)&mid) | (((w>>from)&3ull)<<to);
        dst[j]=(old[rankof(v)]+prev[j])%7;
    }
}
/* buf[j] holds the result for prefix length j of the preceding number
   of nonempty blocks. At iteration i, B[s] also allows an empty last
   block and requires at least s trailing positions outside that block. */
API int step19(int h){
    if(h!=state||h<2||h>6)return -1;
    byte *B[19];
    for(int j=0;j<=18;j++)B[j]=buf[19+j];
    byte *tmp=buf[38];
    for(int j=0;j<h-1;j++)memset(buf[j],0,W);
    for(int s=0;s<=h-1;s++)memcpy(B[s],buf[h-1],W);
    memset(buf[h-1],0,W);
    for(int i=h-1;i<18;i++){
        memcpy(B[i+1],buf[i+1],W);
        for(int s=i;s>=0;s--){
            addshift(tmp,B[s],B[s+1],i,s);
            byte *z=B[s];B[s]=tmp;tmp=z;
        }
        /* Remove the empty-last-block term before proceeding to h+1. */
        for(u32 k=0;k<W;k++)buf[i+1][k]=(7+B[0][k]-B[i+1][k])%7;
    }
    state++;
    return h;
}
API int hist19(int j,u32 *out){
    if(state<2||j<1||j>18)return -1;
    for(int i=0;i<7;i++)out[i]=0;
    for(u32 k=0;k<W;k++){
        byte v=buf[j][k];if(v>6)return -2;
        out[v]++;
    }
    return state-1;
}
API int sample19(int j,u64 w){
    if(state<2||j<0||j>18||w>=(1ull<<36))return -1;
    u32 k=rankof(w);
    if(k>=W||words[k]!=w)return -2;
    return buf[j][k];
}
API void close19(void){
    for(int i=0;i<40;i++){free(buf[i]);buf[i]=0;}
    free(words);words=0;filled=0;state=0;
}
