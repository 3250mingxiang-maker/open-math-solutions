/* Modular linear algebra on bytes, single thread. Requires clang, AVX512 VNNI.
   Eliminating panels of up to 384 rows over F_7 by exact row operations. */
typedef unsigned char B;
typedef unsigned int U;
typedef unsigned short S;
typedef int Vec __attribute__((vector_size(64),aligned(1)));
typedef B Bytes __attribute__((vector_size(16),aligned(1)));
#define API __declspec(dllexport)
#define MAX 384
static const int inv[7]={0,1,4,5,2,3,6};
API int panel(int m,int n,const B *a,B *out,int *p,int *src,S *mem){
    if(m>MAX || m<1 || n>40000 || n<1)return -1;
    int t=0;
    for(int r=0;r<m;r++,a+=n){
        S *w=mem+t*n;
        for(int i=0;i<n;i++)w[i]=a[i];
        for(int j=0;j<t;j++){
            int c=7-w[p[j]]%7;
            const S *b=mem+j*n;
            if(c!=7)for(int i=0;i<n;i++)w[i]+=c*b[i];
        }
        int j=0;
        while(j<n && w[j]%7==0)j++;
        if(j==n)continue;
        int h=inv[w[j]%7];
        for(int i=0;i<n;i++)w[i]=((int)w[i]*h)%7;
        p[t]=j;src[t]=r;t++;
    }
    for(int j=t-1;j>=0;j--){
        S *w=mem+j*n;
        for(int h=j+1;h<t;h++){
            const S *b=mem+h*n;
            int c=7-w[p[h]]%7;
            if(c!=7)for(int i=0;i<n;i++)w[i]+=c*b[i];
        }
        for(int i=0;i<n;i++)out[j*n+i]=w[i]=w[i]%7;
    }
    return t;
}
/* Replace each row of A by A[free]-A[piv]*R. Input p starts with K
   pivots then the n free columns. Right factor packed for 48 outputs. */
typedef U U1 __attribute__((aligned(1),may_alias));
#define Z(a,b) Vec a##b=(Vec){0}
#define CLEAR(a) Z(a,0);Z(a,1);Z(a,2)
#define STEP(c,x,y) c=__builtin_ia32_vpdpbusd512(c,x,y)
#define ADD(i,t) {Vec u=(Vec){}+(int)*(const U1*)(x[i]+k); STEP(t##0,u,v0); STEP(t##1,u,v1); STEP(t##2,u,v2);}
#define STORE(c,off) {Vec s=c+__builtin_convertvector(*(const Bytes*)(y+off),Vec); *(Bytes*)(y+off)=__builtin_convertvector(s%7,Bytes);}
#define FINISH(i,t) {B *y=out+(r+i)*n+j; STORE(t##0,0);STORE(t##1,16);STORE(t##2,32);}
API int update(int m,int K,int n,const B *a,const int *p,const B *R,B *out){
    if(K>MAX||m<0||n<0||n>40000||K<1)return -1;
    const int w=n+K;
    B x[8][MAX];
    for(int r=0;r<m;r++)for(int i=0;i<n;i++)out[r*n+i]=a[r*w+p[K+i]];
    int K4=(K+3)/4*4;
    for(int start=0;start<m;start+=256){
        int end=start+256<m?start+256:m;
        B pack[256][MAX];
        for(int r=start;r<end;r++){
            for(int i=0;i<K;i++)pack[r-start][i]=7-a[r*w+p[i]];
            for(int i=K;i<K4;i++)pack[r-start][i]=0;
        }
        int j=0;
        for(;j+48<=n;j+=48){
            B v[MAX*48];
            for(int k=0;k<K4;k+=4){
                for(int d=0;d<4;d++)for(int i=0;i<48;i++)v[k*48+4*i+d]=k+d<K?R[(k+d)*n+j+i]:0;
            }
            int r=start;
            for(;r+8<=end;r+=8){
                CLEAR(a);CLEAR(b);CLEAR(c);CLEAR(d);CLEAR(e);CLEAR(f);CLEAR(g);CLEAR(h);
                const B (*x)[MAX]=pack+(r-start);
                for(int k=0;k<K4;k+=4){
                    const Vec *u=(const Vec*)(v+k*48);
                    Vec v0=u[0],v1=u[1],v2=u[2];
                    ADD(0,a);ADD(1,b);ADD(2,c);ADD(3,d);ADD(4,e);ADD(5,f);ADD(6,g);ADD(7,h);
                }
                FINISH(0,a);FINISH(1,b);FINISH(2,c);FINISH(3,d);FINISH(4,e);FINISH(5,f);FINISH(6,g);FINISH(7,h);
            }
            for(;r<end;r++){
                CLEAR(t);
                const B (*x)[MAX]=pack+(r-start);
                for(int k=0;k<K4;k+=4){
                    const Vec *u=(const Vec*)(v+k*48);
                    Vec v0=u[0],v1=u[1],v2=u[2];
                    ADD(0,t);
                }
                FINISH(0,t);
            }
        }
        for(int r=start;r<end;r++){
            U s[48]={0};
            for(int k=0;k<K;k++)for(int i=j;i<n;i++)s[i-j]+=pack[r-start][k]*R[k*n+i];
            for(int i=j;i<n;i++)out[r*n+i]=(s[i-j]+out[r*n+i])%7;
        }
    }
    return 0;
}
