/* Single-threaded, exact principal coefficient sieve. Integers are GMP mpz.
   Arrays are truncated only above the largest coefficient index queried.
   All values are positive; the two strings per n are the small-prime product
   in the first coefficient and the remaining common divisor. */
#include "gmp.h"
#define MAXM 20000
static mpz_t a[MAXM+1], b[MAXM+1];
static mpz_t prod, nearp, oldp, tmp, gcdv, nearv;
static int n0, top;
__declspec(dllexport) int begin_sieve(int n) {
    if (n<2 || n>2*MAXM || n0) return -1;
    top=(n+1)/2;
    for (int j=0; j<=top; j++) {mpz_init(a[j]);mpz_init(b[j]);}
    mpz_init_set_ui(prod,1); mpz_init_set_ui(nearp,1); mpz_init_set_ui(oldp,1);
    mpz_init(tmp);mpz_init(gcdv);mpz_init(nearv);
    mpz_set_ui(a[0],1);mpz_set_ui(b[0],1);
    n0=1;return 0;
}
__declspec(dllexport) int sieve_step(int n,int l,int h,int h1,int limit, char *nearbuf, char *gcdbuf) {
    if (n!=n0 || n<1 || n>2*top || l<1 || h<1 || h1<1) return -2;
    ++n0;
    for(int j=n<top?n:top;j>=1;--j) {
        mpz_addmul_ui(a[j],a[j-1],(unsigned long)n);
        mpz_addmul_ui(b[j],b[j-1],(unsigned long)n*n);
    }
    /* h,h1 are primes among 2n-1,2n (or 1); l similarly for n+1. */
    mpz_mul_ui(prod,prod,h);
    mpz_mul_ui(prod,prod,h1);
    mpz_mul_ui(oldp,oldp,l);
    if(n==1) {mpz_set_ui(oldp,2);return 0;}
    mpz_divexact(nearp,prod,oldp);
    int m=n/2;
    mpz_gcd(nearv,nearp,a[m]);
    mpz_gcd(gcdv,a[m],(n&1)?a[m+1]:b[m]);
    while(mpz_cmp_ui(gcdv,1)>0) {
        mpz_gcd(tmp,prod,gcdv);
        if(mpz_cmp_ui(tmp,1)==0) break;
        mpz_divexact(gcdv,gcdv,tmp);
    }
    if (mpz_sizeinbase(nearv,16)+2>limit || mpz_sizeinbase(gcdv,16)+2>limit) return -3;
    mpz_get_str(nearbuf,16,nearv);
    mpz_get_str(gcdbuf,16,gcdv);
    return (int)mpz_sizeinbase(a[m],2);
}
