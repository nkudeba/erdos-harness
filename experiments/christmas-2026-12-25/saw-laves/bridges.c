/* bridges.c: counts irreducible bridges (or, with the word all, all bridges) on a periodic lattice, start vertex first (forward search).
   A bridge from s_0 is a self-avoiding walk with h(s_0) < h(s_i) <= h(s_n) for 0 < i <= n, where h(class,x,y) = A x + B y + H[class].
   An index 0 < j < n is a cut if h(s_i) <= h(s_j) for i <= j and h(s_i) > h(s_j) for i > j. Irreducible: no cut.
   usage: bridges table heights N threads out [all]     heights file: A B H[0] .. H[nc-1]   (integers)
   out: one line "c d n count" for every non-zero count; one finished start class at a time, finished classes are skipped on a restart. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
typedef unsigned long long u64;
enum { MC=12, MD=12, MN=64 };
static int nc,deg[MC],nb[MC][MD],dx[MC][MD],dy[MC][MD],N,W,off[MC][MD]; static long A,B,H[MC],dh[MC][MD],up[MC][MN],dn[MC][MN],rise[MN]; static int all;
typedef struct { int len; unsigned char s[16]; } Pre; static Pre *pre; static int npre,cap,nextp; static int C0,L0; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
typedef struct { unsigned char *occ; u64 b[MN][MC]; long lev[MN]; } Th;     /* lev: levels of the possible cuts so far, increasing */
static void die(const char*s){ fprintf(stderr,"%s\n",s); exit(1); }
/* can a walk at level g (class e), highest level m, lowest possible cut z, become an irreducible bridge within left steps? */
static int hope(int e,long g,long m,int cut,long z,int left){
  if(!cut||all) return g+up[e][left]>=m;
  int a=1; while(a<left&&g+dn[e][a]>z) a++; return a<left&&z+rise[left-a]>=m; }
/* p occupied, class c, level h over the start, highest so far mx, n steps made, k possible cuts (the present vertex among them if it is highest) */
static void rec(Th*t,int p,int c,long h,long mx,int n,int k,int stop,Pre*w){
  if(n==stop){ if(npre==cap) pre=realloc(pre,sizeof(Pre)*(cap=cap*2+1024)); pre[npre]=*w; pre[npre++].len=n; return; }
  int left=N-n-1;
  for(int i=0;i<deg[c];i++){ long g=h+dh[c][i]; if(g<=0) continue; int q=p+off[c][i]; if(t->occ[q]) continue; int e=nb[c][i],l=k; long m=mx;
    while(l&&t->lev[l-1]>=g) l--;                                   /* levels >= g are no cuts any more */
    if(g>=mx){ if(!l||all) t->b[n+1][e]++; m=g; }
    if(!left||!hope(e,g,m,l,t->lev[0],left)) continue;
    long keep=t->lev[l]; int l2=l; if(g>=mx) t->lev[l2++]=g;
    t->occ[q]=1; if(w) w->s[n]=i; rec(t,q,e,g,m,n+1,l2,stop,w); t->occ[q]=0; t->lev[l]=keep; } }
static void*work(void*v){ Th*t=v; int o=((N+2)*W+N+2)*nc;
  for(;;){ pthread_mutex_lock(&mu); int k=nextp++; pthread_mutex_unlock(&mu); if(k>=npre) return 0;
    int st[20],p=o+C0,c=C0,l=0; long h=0,mx=0; t->occ[p]=1; st[0]=p; for(int j=0;j<pre[k].len;j++){ int i=pre[k].s[j]; h+=dh[c][i]; while(l&&t->lev[l-1]>=h) l--; if(h>=mx){ mx=h; t->lev[l++]=h; } p+=off[c][i]; c=nb[c][i]; t->occ[p]=1; st[j+1]=p; }
    rec(t,p,c,h,mx,pre[k].len,l,-1,0); for(int j=0;j<=pre[k].len;j++) t->occ[st[j]]=0; } }
int main(int ac,char**av){ if(ac<6) die("usage: bridges table heights N threads out [all]"); all=ac>6; FILE*f=fopen(av[1],"r"); if(!f||fscanf(f,"%d",&nc)!=1||nc>MC) die("table");
  for(int c=0;c<nc;c++){ if(fscanf(f,"%d",&deg[c])!=1||deg[c]>MD) die("deg"); for(int i=0;i<deg[c];i++) if(fscanf(f,"%d %d %d",&nb[c][i],&dx[c][i],&dy[c][i])!=3) die("nb"); } fclose(f);
  f=fopen(av[2],"r"); if(!f||fscanf(f,"%ld %ld",&A,&B)!=2) die("heights"); for(int c=0;c<nc;c++) if(fscanf(f,"%ld",&H[c])!=1) die("heights"); fclose(f);
  N=atoi(av[3]); int T=atoi(av[4]); if(N<2||N>=MN-1||T<1||T>16) die("N"); W=2*N+5; L0=N>14?7:1;
  for(int c=0;c<nc;c++) for(int i=0;i<deg[c];i++){ if(abs(dx[c][i])>1||abs(dy[c][i])>1) die("shift"); off[c][i]=(dx[c][i]*W+dy[c][i])*nc+nb[c][i]-c; dh[c][i]=A*dx[c][i]+B*dy[c][i]+H[nb[c][i]]-H[c]; }
  for(int r=1;r<=N;r++) for(int c=0;c<nc;c++){ long b=0; for(int i=0;i<deg[c];i++){ long g=dh[c][i]+up[nb[c][i]][r-1]; if(g>b) b=g; } up[c][r]=b; }
  for(int r=1;r<=N;r++) for(int c=0;c<nc;c++){ long b=0; for(int i=0;i<deg[c];i++){ long g=dh[c][i]+dn[nb[c][i]][r-1]; if(g<b) b=g; } dn[c][r]=b; if(up[c][r]>rise[r]) rise[r]=up[c][r]; }
  int done[MC]={0}; if((f=fopen(av[5],"r"))){ char l[200]; int c; while(fgets(l,200,f)) if(sscanf(l,"done %d",&c)==1&&c>=0&&c<nc) done[c]=1; fclose(f); }
  for(C0=0;C0<nc;C0++) if(!done[C0]){ Th*t=calloc(T+1,sizeof(Th)); for(int k=0;k<=T;k++) t[k].occ=calloc((size_t)W*W*nc,1);
    int o=((N+2)*W+N+2)*nc+C0; Pre w; npre=nextp=0; t[T].occ[o]=1; rec(&t[T],o,C0,0,0,0,0,L0,&w); pthread_t th[16];
    for(int k=0;k<T;k++) pthread_create(&th[k],0,work,&t[k]); for(int k=0;k<T;k++) pthread_join(th[k],0);
    if(!(f=fopen(av[5],"a"))) die("out"); for(int n=1;n<=N;n++) for(int e=0;e<nc;e++){ u64 s=0; for(int k=0;k<=T;k++) s+=t[k].b[n][e]; if(s) fprintf(f,"%d %d %d %llu\n",C0,e,n,s); }
    fprintf(f,"done %d N %d\n",C0,N); fclose(f); for(int k=0;k<=T;k++) free(t[k].occ); free(t); }
  return 0; }
