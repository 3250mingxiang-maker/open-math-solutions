/* Standalone recurrence for the Round 6 replay, one GMP thread.
   Return actual coefficients. Primality and gcds are handled by Python.
   Only propagate an index j if it can feed a final index at most 8192
   and j + (16384-n) >= 8192. This includes every queried index. */
#include "gmp.h"
#define M 8192
static mpz_t row[2][M+1];
static int done = 0;
__declspec(dllexport) int coefficients6(int n, int size, char *first, char *second) {
    if(n!=done+1 || n<1 || n>2*M) return 1;
    if(!done) {
        for(int u=0;u<2;u++) {
            for(int j=0;j<=M;j++) mpz_init(row[u][j]);
            mpz_set_ui(row[u][0],1);
        }
    }
    for(int u=0;u<2;u++) {
        unsigned long mul = u ? (unsigned long)n*n : (unsigned long)n;
        for(int j=(n>M?M:n); j>=1 && j>=n-M; --j)
            mpz_addmul_ui(row[u][j],row[u][j-1],mul);
    }
    done=n;
    mpz_srcptr x=row[0][n/2];
    mpz_srcptr y=row[1-(n%2)][(n+1)/2];
    if(mpz_sizeinbase(x,16)+2>size || mpz_sizeinbase(y,16)+2>size) return 2;
    mpz_get_str(first,16,x);
    mpz_get_str(second,16,y);
    return 0;
}
