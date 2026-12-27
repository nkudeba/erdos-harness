#include <stdio.h>
#include <stdint.h>
typedef uint64_t u64;
static int V=31,T=4; static u64 binom[70][12];
static inline int rank_of_mask(u64 m) { int r = 0, i = 1; while (m) { int a = __builtin_ctzll(m); r += (int)binom[a][i]; i++; m &= m - 1; } return r; }
static void unrank(int r, int *out) { int x = V - 1; for (int i = T; i >= 1; i--) { while (binom[x][i] > (u64)r) x--; out[i - 1] = x; r -= (int)binom[x][i]; x--; } }
int main(){ for (int n = 0; n < 70; n++) { binom[n][0] = 1; for (int r = 1; r < 12; r++) binom[n][r] = n ? binom[n - 1][r - 1] + binom[n - 1][r] : 0; }
 int bad=0; for(int r=0;r<(int)binom[V][T];r++){int tp[8];unrank(r,tp);u64 m=0;for(int i=0;i<T;i++)m|=1ULL<<tp[i]; if(__builtin_popcountll(m)!=T||rank_of_mask(m)!=r){bad++; if(bad<5)printf("bad r=%d -> %d %d %d %d\n",r,tp[0],tp[1],tp[2],tp[3]);}}
 printf("bad=%d of %d\n",bad,(int)binom[V][T]); }
