/* Independent brute-force check of the least K with an integer N, 0 < N - K*alpha < K*delta  (alpha = log2 3).
 * 128-bit fixed point: A = floor(frac(alpha)*2^128) (so K*frac(alpha)*2^128 lies in [K*A, K*A+K) mod 2^128),
 * delta*2^128 in [DLO, DHI]. Scans K = 1..KMAX and prints every K that MIGHT satisfy the condition (using the
 * enclosures in the favourable direction) and whether it CERTAINLY does.
 * usage: brute A_hi A_lo DLO_hi DLO_lo DHI_hi DHI_lo KMAX   (hex 64-bit halves)                                     */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static u128 mk(const char*h,const char*l){ return ((u128)strtoull(h,0,16)<<64) | (u128)strtoull(l,0,16); }
int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage\n");return 2;}
  u128 A=mk(argv[1],argv[2]), DLO=mk(argv[3],argv[4]), DHI=mk(argv[5],argv[6]);
  uint64_t KMAX=strtoull(argv[7],0,10);
  u128 S=0, TLO=0, THI=0; uint64_t found=0;
  for(uint64_t K=1; K<=KMAX; K++){
    S+=A; TLO+=DLO; THI+=DHI;                 /* S = K*A mod 2^128 */
    u128 dup = (u128)0 - S;                    /* upper bound of d(K)*2^128 = 2^128 - S (S != 0) */
    u128 dlo = dup - (u128)K;                  /* lower bound; wraps (huge) if S > 2^128-K: then frac(K alpha) may be ~1 */
    int straddle = (S > (u128)0 - (u128)K) || S==0;
    if(straddle || dlo < THI){
      int certain = (!straddle) && (dup < TLO);
      printf("K=%llu candidate certain=%d straddle=%d\n",(unsigned long long)K,certain,straddle);
      if(++found>=3) break;
    }
  }
  printf("scanned up to %llu, candidates printed above (stops after 3)\n",(unsigned long long)KMAX);
  return 0;
}
