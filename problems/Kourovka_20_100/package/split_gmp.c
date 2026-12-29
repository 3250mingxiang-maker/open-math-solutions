/* Batched exact generalized Vandermonde permanents. No modular approximation.
   A product DAG shares factors between column sets. Only one caller at a time.
   When omit=1 each result has d entries, one for each omitted input point. */
#include "gmp.h"

#define D 32
#define N 64
#define MAXOPS 60000
#define MAXT 4000
static mpz_t pow2[D][N], v[N+MAXOPS], result[D][MAXT], branch[D][MAXT], w, diff;

__declspec(dllexport) int batch(int d, int n, const int *xs, int omit,
        int nop, const int *ops, int nt, const int *targets, int stride, char *out) {
    if (d<1 || d>D || n<1 || n>N || nt<1 || nt>MAXT || nop<0 || nop>MAXOPS ||
        (omit!=0 && omit!=1) || stride<2) return -1;
    const int width=omit?d:1;
    for (int i=0;i<d;i++) if (xs[i]<1) return -2;
    for (int i=0;i<2*nop;i++) if (ops[i]<0 || ops[i]>=n+i/2) return -3;
    for (int i=0;i<nt;i++) if (targets[i]<0 || targets[i]>=n+nop) return -4;
    for (int j=0;j<n+nop;j++) mpz_init(v[j]);
    for (int i=0;i<d;i++) for (int j=0;j<n;j++) {
        mpz_init(pow2[i][j]);
        mpz_ui_pow_ui(pow2[i][j],(unsigned)xs[i],(unsigned)j);
        mpz_add(v[j],v[j],pow2[i][j]);
        mpz_mul_2exp(pow2[i][j],pow2[i][j],1);
    }
    for(int b=0;b<width;b++) for (int t=0;t<nt;t++) {
        mpz_init(result[b][t]); mpz_init(branch[b][t]);
    }
    mpz_init(w); mpz_init(diff);
    /* x[0] has positive sign throughout. Bit b of mask negates x[b+1]. */
    unsigned end=1u<<(d-1);
    for (unsigned mask=0;mask<end;mask++) {
        if (mask) {
            unsigned change=(mask-1)^mask;
            for (int i=1;change;i++,change>>=1) {
                if ((mask>>(i-1))&1u) {
                    for(int j=0;j<n;j++) mpz_sub(v[j],v[j],pow2[i][j]);
                } else {
                    for(int j=0;j<n;j++) mpz_add(v[j],v[j],pow2[i][j]);
                }
            }
        }
        for (int j=0;j<nop;j++) mpz_mul(v[n+j],v[ops[2*j]],v[ops[2*j+1]]);
        int neg=__builtin_parity(mask);
        if (!omit) {
            for(int t=0;t<nt;t++) {
                if (neg) mpz_sub(result[0][t],result[0][t],v[targets[t]]);
                else mpz_add(result[0][t],result[0][t],v[targets[t]]);
            }
        } else {
            /* Binary block sums. At a merge, left minus right is the
               contribution to the omitted-point sign for this bit. */
            const int h=__builtin_ctz(mask+1u);
            for(int t=0;t<nt;t++) {
                if (neg) mpz_neg(w,v[targets[t]]);
                else mpz_set(w,v[targets[t]]);
                for (int b=0;b<h;b++) {
                    mpz_sub(diff,branch[b][t],w);
                    mpz_add(result[b+1][t],result[b+1][t],diff);
                    mpz_add(w,w,branch[b][t]);
                }
                mpz_swap(branch[h][t],w);
            }
        }
    }
    int code=0;
    for(int b=0;b<width;b++) for(int t=0;t<nt;t++) {
        if (omit && b==0) mpz_swap(result[b][t],branch[d-1][t]);
        if (!mpz_divisible_2exp_p(result[b][t],d-1) || mpz_sgn(result[b][t])<=0)
            code=-5;
        mpz_tdiv_q_2exp(result[b][t],result[b][t],d-1);
        if (mpz_sizeinbase(result[b][t],16)+1>(unsigned)stride) code=-6;
        if (!code) mpz_get_str(out+(b*nt+t)*stride,16,result[b][t]);
        mpz_clear(result[b][t]); mpz_clear(branch[b][t]);
    }
    mpz_clear(w); mpz_clear(diff);
    for(int i=0;i<d;i++) for (int j=0;j<n;j++) mpz_clear(pow2[i][j]);
    for(int j=0;j<n+nop;j++) mpz_clear(v[j]);
    return code;
}
