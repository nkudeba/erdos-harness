/* Independent check, no formula used. PL by breadth-first search over positions with palindromes tested on a word and its reversal as 64-bit masks.
   mode "brute M": over all binary words of length <= M: max PL, number of words attaining it, for lengths = 2 mod 6 print them;
   mode "table N T": least length <= T of a word with P<=N and some factor with PL >= 2N-1 (exhaustive, only pruning: a prefix with PL > N). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u;
static int M,N; static u w; /* bit i = letter i */ static u rv; /* reversal kept so that bit i = letter len-1-i */
static uint32_t pe[64]; /* pe[e] bit s: letters s..e-1 palindrome */
static int g[64][64]; /* g[s][e] = PL of factor s..e */
static long long cnt[64],nw[64]; static int best[64]; static u ex[64][8];
static int ispal(u w,u r,int len,int s,int e){ int L=e-s; u m=(L==64)?~0ULL:((1ULL<<L)-1); return ((w>>s)&m)==((r>>(len-e))&m); }
static int pl0[64];
static void brute(int len){ if(len){ int b=99; for(int s=0;s<len;s++) if(ispal(w,rv,len,s,len)&&pl0[s]+1<b) b=pl0[s]+1; pl0[len]=b; if(b>best[len]){best[len]=b;cnt[len]=0;} if(b==best[len]){ if(cnt[len]<8) ex[len][cnt[len]]=w; cnt[len]++; } }
 if(len==M) return; for(int c=0;c<(len?2:1);c++){ u ow=w,or=rv; w|=(u)c<<len; rv=(rv<<1)|c; brute(len+1); w=ow; rv=or; } }
static int found;
static void tab(int len,int T){ if(found) return; if(len){ uint32_t pm=0; for(int s=0;s<len;s++) if(ispal(w,rv,len,s,len)) pm|=1u<<s;
   for(int s=len-1;s>=0;s--){ int b=99; for(int t=s;t<len;t++) if(pm>>t&1){ int v=(t==s?0:g[s][t])+1; if(v<b)b=v; } g[s][len]=b; }
   if(g[0][len]>N) return; for(int s=0;s<len;s++) if(g[s][len]>=2*N-1){ found=len; printf("N=%d length %d: ",N,len); for(int i=0;i<len;i++) putchar('0'+(int)(w>>i&1)); puts(""); return; } }
 if(len==T) return; for(int c=0;c<(len?2:1);c++){ u ow=w,or=rv; w|=(u)c<<len; rv=(rv<<1)|c; tab(len+1,T); w=ow; rv=or; } }
int main(int c,char**v){ if(!strcmp(v[1],"brute")){ M=atoi(v[2]); brute(0); for(int l=1;l<=M;l++){ int f=l/6+(l+4)/6+1; printf("m=%d max PL=%d formula %d words (first letter 0) %lld",l,best[l],f,cnt[l]); if(cnt[l]<=8&&(l%6==2||l==11)) for(int i=0;i<cnt[l];i++){ putchar(' '); for(int j=0;j<l;j++) putchar('0'+(int)(ex[l][i]>>j&1)); } puts(""); } }
 else { N=atoi(v[2]); int T=atoi(v[3]); for(int t=1;t<=T&&!found;t++){ w=rv=0; tab(0,t);} if(!found) printf("N=%d: none up to length %d\n",N,T); } }
