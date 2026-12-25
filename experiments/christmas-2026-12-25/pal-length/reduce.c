/* Reducibility tree for the upper bound K(m) <= f(m) = m/6 + (m+4)/6 + 1.
   A word is "reducible" if some nonempty prefix of length l is a product of k palindromes with l >= 3k (k even) or l >= 3k+1 (k odd).
   Then f(m-l)+k <= f(m). DFS lists irreducible words by length; finite tree => induction works. */
#include <stdio.h>
#include <string.h>
#define M 400
static char w[M]; static unsigned char pal[M][M]; static int g[M]; static long long cnt[M]; static int maxl, cap;
static void dfs(int j){ cnt[j]++; if(j>maxl)maxl=j; if(j>=cap)return;
 for(int x=0;x<(j?2:1);x++){ w[j]=x; int e=j+1; pal[e][e]=1; pal[e][e-1]=1; for(int i=0;i<e-1;i++) pal[e][i]= w[i]==w[e-1] && pal[e-1][i+1];
  int b=999; for(int i=0;i<e;i++) if(pal[e][i]&&g[i]+1<b) b=g[i]+1; g[e]=b;
  /* minimal k is best? k and k+1 both allowed: k even needs e>=3k, k odd e>=3k+1; k+1 is never easier than k except parity: e>=3(k+1) implies e>=3k+1 */
  int red = (b%2==0)? e>=3*b : e>=3*b+1; if(red) continue; dfs(e);} }
int main(int c,char**v){ cap=60; pal[0][0]=1; g[0]=0; dfs(0); printf("deepest irreducible length %d (cap %d)\n",maxl,cap); for(int i=0;i<=maxl;i++) printf("%d:%lld ",i,cnt[i]); puts(""); }
