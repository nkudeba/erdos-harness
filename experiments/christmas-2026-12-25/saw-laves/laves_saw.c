/* laves_saw.c: upper bounds on the connective constant of a periodic planar graph from walks with a finite memory.

   A state is a self-avoiding walk S = (s_0..s_m) ending at the current vertex, all of whose vertices were visited by the
   true walk, in this order.  size(S) = m + d(s_0,s_m), d = graph distance.  After a step to a free vertex v, W = S.v:
     - if size(W) <= K the new state is W;
     - otherwise the walk forgets: the new state is one of the candidates of W, namely the longest suffix of size <= k0 of
       W or of a walk made from W by short cuts (w_i, w_j adjacent, i < j-1: drop w_{i+1}..w_{j-1}), at most CM of them.
       The candidate with the smallest value x is taken.
   With TR = 1 a step is refused when the new vertex, or the oldest vertex s_0, has no infinite path that avoids W: a walk
   that extends to infinity at both ends never does this, and such walks have the same growth rate (Grimmett, Holroyd, Peres).
   With CM = 0, TR = 0, K = k0 this counts exactly the walks without a closed loop of length <= K.
   Only states with k0 - DL <= size <= k0 carry a stored value x (these are the possible results of forgetting).  Other
   values come from a depth-first pass.  Walks are stored up to translations and the point group.

   usage: laves_saw table K k0 [B]C TR DL threads maxiter seconds out.cert [margin]      (out.cert = - for no certificate)
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXC 12
#define MAXD 12
#define MAXG 24
#define MAXK 48

typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;

static int nc, deg[MAXC], nbc[MAXC][MAXD], nbx[MAXC][MAXD], nby[MAXC][MAXD], rev_[MAXC][MAXD];
static int ng, gcl[MAXG][MAXC], gpi[MAXG][MAXC][MAXD], repc[MAXC];
static int K, K0, NT, TD, CM, BR, TR, DL, H=99, TRY=1, A4=4, RAD;
#define SZ(m,d) ((m)+((A4*(d)+3)>>2))   /* size of a state: length plus A4/4 times the distance of its ends */
static int rlen[MAXC], roff[MAXC][96];   /* ring: the vertices that share a face with a vertex, in cyclic order */
static u8 *esc_[MAXC];                   /* esc_[c][pos] = 1: pos is in the infinite part of {d(c,.) >= RAD} */
static int R, W, CEN, GRID;
static int off_[MAXC][MAXD];
static u8 *dist_[MAXC];              /* dist_[c][CEN*nc + delta + c'] */
static u64 PS[MAXK][MAXC][MAXD+1][MAXD+1]; /* PS[rem][c][back][i] */
static u64 WN[MAXK][MAXC][MAXD+1];
static u64 Off[MAXK][MAXC], Utot;
static int ncand[MAXC], candg[MAXC][MAXG];

static int SH = 16;
static u32 *bst; static u64 nb_; static u32 *low; static u32 L; static float *x;
static double lam, ilam;
static int frozen, first;
static double FLOOR=1e-8;   /* least value of x (values are scaled to a maximum of 1) */

static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+1e-9*t.tv_nsec; }
static void die(const char*s){ fprintf(stderr,"%s\n",s); exit(1); }

static void load(const char *fn){
  FILE *f=fopen(fn,"r"); if(!f) die("no table");
  if(fscanf(f,"%d",&nc)!=1||nc>MAXC) die("nc");
  for(int c=0;c<nc;c++){ if(fscanf(f,"%d",&deg[c])!=1||deg[c]>MAXD) die("deg");
    for(int i=0;i<deg[c];i++) if(fscanf(f,"%d %d %d",&nbc[c][i],&nbx[c][i],&nby[c][i])!=3) die("nb"); }
  if(fscanf(f,"%d",&ng)!=1||ng>MAXG) die("ng");
  for(int g=0;g<ng;g++) for(int c=0;c<nc;c++){ if(fscanf(f,"%d",&gcl[g][c])!=1) die("g");
    for(int i=0;i<deg[c];i++) if(fscanf(f,"%d",&gpi[g][c][i])!=1) die("g"); }
  fclose(f);
  for(int c=0;c<nc;c++) for(int i=0;i<deg[c];i++){ int d=nbc[c][i]; rev_[c][i]=-1;
    for(int j=0;j<deg[d];j++) if(nbc[d][j]==c&&nbx[d][j]==-nbx[c][i]&&nby[d][j]==-nby[c][i]) rev_[c][i]=j;
    if(rev_[c][i]<0) die("rev"); }
  for(int c=0;c<nc;c++){ int m=c; for(int g=0;g<ng;g++) if(gcl[g][c]<m) m=gcl[g][c]; repc[c]=m; }
  for(int c=0;c<nc;c++){ ncand[c]=0; for(int g=0;g<ng;g++) if(gcl[g][c]==repc[c]) candg[c][ncand[c]++]=g; }
}

static void geometry(void){
  int ms=1; for(int c=0;c<nc;c++) for(int i=0;i<deg[c];i++){ int a=abs(nbx[c][i]),b=abs(nby[c][i]); if(a>ms)ms=a; if(b>ms)ms=b; }
  R=2*ms*(K/2+3); W=2*R+1; CEN=(R*W+R)*nc; GRID=W*W*nc;
  for(int c=0;c<nc;c++) for(int i=0;i<deg[c];i++) off_[c][i]=(nbx[c][i]*W+nby[c][i])*nc+nbc[c][i]-c;
  int *q=malloc(sizeof(int)*GRID);
#define INW(p,e,i) (abs((p)/nc/W-R+nbx[e][i])<=R && abs((p)/nc%W-R+nby[e][i])<=R)
  for(int c=0;c<nc;c++){ dist_[c]=malloc(GRID); memset(dist_[c],200,GRID); int h=0,t=0; q[t++]=CEN+c; dist_[c][CEN+c]=0;
    while(h<t){ int p=q[h++]; int e=p%nc; int dd=dist_[c][p]; if(dd>=100) continue;
      for(int i=0;i<deg[e];i++) if(INW(p,e,i)){ int r=p+off_[e][i]; if(dist_[c][r]==200){ dist_[c][r]=dd+1; q[t++]=r; } } }
    esc_[c]=calloc(GRID,1); h=t=0;
    for(int p=0;p<GRID;p++){ int X=p/nc/W,Y=p/nc%W; if((X==0||Y==0||X==W-1||Y==W-1)&&dist_[c][p]>=RAD){ esc_[c][p]=1; q[t++]=p; } }
    while(h<t){ int p=q[h++]; int e=p%nc; for(int i=0;i<deg[e];i++) if(INW(p,e,i)){ int r=p+off_[e][i];
      if(!esc_[c][r]&&dist_[c][r]>=RAD){ esc_[c][r]=1; q[t++]=r; } } } }
  free(q);
  for(int c=0;c<nc;c++){ rlen[c]=0; for(int i=0;i<deg[c];i++){ /* face between neighbour i and neighbour i+1 */
      int e=nbc[c][i], o=off_[c][i], k=rev_[c][i]; 
      for(;;){ roff[c][rlen[c]++]=o; k=(k+deg[e]-1)%deg[e]; int e2=nbc[e][k], o2=o+off_[e][k], k2=rev_[e][k];
        if(o2==off_[c][(i+1)%deg[c]]&&e2==nbc[c][(i+1)%deg[c]]) break;
        o=o2; e=e2; k=k2; if(rlen[c]>90) die("ring"); } } }
}

static void ranks(int maxlen){
  for(int c=0;c<nc;c++) for(int b=0;b<=deg[c];b++) WN[0][c][b]=1;
  for(int r=1;r<=maxlen;r++) for(int c=0;c<nc;c++) for(int b=0;b<=deg[c];b++){ u64 s=0;
    for(int i=0;i<deg[c];i++) if(i!=b) s+=WN[r-1][nbc[c][i]][rev_[c][i]]; WN[r][c][b]=s; }
  for(int r=0;r<maxlen;r++) for(int c=0;c<nc;c++) for(int b=0;b<=deg[c];b++){ u64 s=0;   /* r = steps left after this one */
    for(int i=0;i<deg[c];i++){ PS[r][c][b][i]=s; if(i!=b) s+=WN[r][nbc[c][i]][rev_[c][i]]; } }
  u64 o=0; for(int m=0;m<=maxlen;m++) for(int c=0;c<nc;c++) if(repc[c]==c){ Off[m][c]=o; o+=WN[m][c][deg[c]]; }
  Utot=o;
}

/* rank of the canonical image of the walk with classes cl[0..m-1] and steps ix[0..m-1] */
static inline u64 canon_rank(const u8 *cl,const u8 *ix,int m){
  int c0=cl[0], n=ncand[c0], cand[MAXG]; memcpy(cand,candg[c0],sizeof(int)*n);
  int j=0; int c=repc[c0], back=deg[c]; u64 r=Off[m][c];
  while(n>1&&j<m){ int cc=cl[j],ii=ix[j],best=99,k=0;
    for(int a=0;a<n;a++){ int v=gpi[cand[a]][cc][ii]; if(v<best){best=v;k=0;cand[k++]=cand[a];} else if(v==best) cand[k++]=cand[a]; }
    n=k; r+=PS[m-1-j][c][back][best]; int nb=rev_[c][best]; c=nbc[c][best]; back=nb; j++; }
  int g=cand[0];
  for(;j<m;j++){ int v=gpi[g][cl[j]][ix[j]]; r+=PS[m-1-j][c][back][v]; int nb=rev_[c][v]; c=nbc[c][v]; back=nb; }
  return r;
}
static inline long find_(u64 r){
  u64 h=r>>SH; u32 a=bst[h],b=bst[h+1]; if(a==b) return -1; u32 t=(u32)(r&((1u<<SH)-1));
  u32 i=a+(u32)(((u64)t*(b-a))>>SH);
  while(i>a&&low[i]>t) i--;
  while(i<b&&low[i]<t) i++;
  if(i<b&&low[i]==t) return i;
  return -1;
}

typedef struct { u32 **b; int nb, cap; u32 used; } Rows;
typedef struct { u8 cl[MAXK+2], ix[MAXK+2]; int p[MAXK+2]; u8 *occ; int mode; u8 multi[MAXK+2]; int nch[MAXK+2]; u8 chi[256],chj[256],chx[256],chy[256]; int chv[256];
  u32 *stamp, cur; int *stk;
  u64 nodes, trunc, land, miss, tried; double maxr, minr, sx, sy; int stop; u64 *lens; Rows*rw; long bestz; long lastz; } Th;

enum { COUNT, FILL, ITER };
#define BLK (1u<<20)
static Rows rows[64]; static atomic_int nextrow;
static void row(Rows*R,u32 z,int n,const u32*c){
  if(R->nb==0||R->used+n+2>BLK){ if(R->nb) R->b[R->nb-1][R->used]=~0u; if(R->nb==R->cap){ R->cap=R->cap?2*R->cap:64; R->b=realloc(R->b,R->cap*sizeof(u32*)); }
    if(!(R->b[R->nb]=malloc(4*(size_t)BLK))) die("memory"); R->nb++; R->used=0; }
  u32*w=R->b[R->nb-1]+R->used; w[0]=z|(u32)n<<28; for(int i=0;i<n;i++) w[1+i]=c[i]; R->used+=n+1; }
static _Atomic u32 *cnt_;

/* is the component of start (free or not) in the complement of the walk infinite? */
static int escapes(Th*t,int start){
  int c0=t->cl[0], base=CEN+c0-t->p[0]; const u8*E=esc_[c0]+base,*D=dist_[c0]+base; int n=0; u32 z=++t->cur; t->stk[n++]=start; t->stamp[start]=z;
  while(n){ int p=t->stk[--n], e=p%nc, n0=n; if(E[p]) return 1;
    for(int i=0;i<deg[e];i++){ int r=p+off_[e][i]; if(t->occ[r]||t->stamp[r]==z) continue; t->stamp[r]=z;
      int k=n++; while(k>n0&&D[t->stk[k-1]]>D[r]){ t->stk[k]=t->stk[k-1]; k--; } t->stk[k]=r; } }
  return 0;
}
/* put vertex q (class e, reached from p[m] by step i) at position m+1; returns 0 if the step is refused */
static inline int push(Th*t,int m,int i,int q,int e){
  t->ix[m]=i; t->cl[m+1]=e; t->p[m+1]=q; t->nch[m+1]=t->nch[m];
  if(TR){ const int*ro=roff[e]; int n=rlen[e], prev=t->occ[q+ro[n-1]]!=0, runs=0;
    for(int k=0;k<n;k++){ int o=t->occ[q+ro[k]]!=0; runs+=o&!prev; prev=o; }
    t->multi[m+1]=runs>1;
    if(t->multi[m]&&!escapes(t,q)) return 0;
    if(runs>1||(m>0&&dist_[t->cl[0]][CEN+t->cl[0]+q-t->p[0]]==1)){ t->occ[q]=m+2; int ok=escapes(t,t->p[0]); t->occ[q]=0; if(!ok) return 0; } }
  if(CM){ int n=t->nch[m];
    for(int k=0;k<deg[e];k++){ int u=q+off_[e][k], o=t->occ[u];
      if(o){ if(o!=m+1){ if(n>=250) die("cuts"); t->chi[n]=o-1; t->chj[n]=m+1; t->chx[n]=rev_[e][k]; t->chv[n]=-1; n++; } }
      else if(BR){ /* free vertex u next to q: blocked for good once at most one neighbour is free (checked again when used) */
        int cu=nbc[e][k], fr=0; for(int l=0;l<deg[cu];l++) fr+=t->occ[u+off_[cu][l]]==0; fr--; /* q itself is not in occ yet */
        if(fr<=1) for(int l=0;l<deg[cu];l++){ int w=u+off_[cu][l], ow=t->occ[w]; if(!ow) continue;
          for(int g=0;g<deg[cu];g++){ int w2=u+off_[cu][g], o2=w2==q?m+2:t->occ[w2]; if(o2<=ow+2||(fr==1&&deg[cu]==3&&o2!=m+2)) continue;
            if(n>=250) die("cuts"); t->chi[n]=ow-1; t->chj[n]=o2-1; t->chx[n]=rev_[cu][l]; t->chy[n]=g; t->chv[n]=u; n++; } } } }
    t->nch[m+1]=n; }
  return 1;
}

/* longest suffix of size <= k0 of the walk (cl, ix, p)[0..n]; returns the index in the table */
static inline long fit(const u8*cl,const u8*ix,const int*p,int n,int from,int*start,int tries){
  int q=p[n],a=from; for(;;a++){ int c=cl[a]; if(SZ(n-a,dist_[c][CEN+(q-p[a])+c])<=K0) break; }
  for(;tries>0&&n-a>=TD;tries--,a++){ long z=find_(canon_rank(cl+a,ix+a,n-a)); if(z>=0){ *start=a; return z; } }
  *start=a; return -1;
}
static inline int usable(Th*t,int k,int q){ int v=t->chv[k]; if(v<0) return 1; if(t->occ[v]||v==q) return 0;   /* q, the newest vertex, is not in occ yet */ int cv=v%nc;
  for(int l=0;l<deg[cv];l++){ int w=v+off_[cv][l]; if(w==q||w==t->p[0]) return 0; } return 1; }
/* does the walk with newest index M have a usable cut whose newer end j has age M-j >= H ? */
static inline int oldcut(Th*t,int M){ if(H>=99) return 0; int q=t->p[M];
  for(int k=0;k<t->nch[M];k++){ if(M-t->chj[k]<H) break; if(usable(t,k,q)) return 1; } return 0; }
static double cuts(Th*t,const u8*cl,const u8*ix,const int*p,const u8*id,int n,int left,int maxi,int u1,int u2,double best){
  /* id[a] = original index of vertex a; short cuts are applied from the new end to the old end */
  int M=id[n], nc_=t->nch[M];
  for(int k=nc_-1;k>=0;k--){ int i=t->chi[k], j=t->chj[k], v=t->chv[k]; if(j>maxi) continue;
    int gap=1;
    if(v>=0){ if(v==u1||v==u2||!usable(t,k,t->p[M])) continue; gap=2; }
    /* original positions 0..maxi are still unchanged, so original index = position there */
    u8 c2[MAXK+2],x2[MAXK+2],id2[MAXK+2]; int p2[MAXK+2]; int sh=j-i-gap, n2=n-sh;
    memcpy(c2,cl,i+1); memcpy(x2,ix,i+1); memcpy(p2,p,sizeof(int)*(i+1)); memcpy(id2,id,i+1); x2[i]=t->chx[k];
    if(gap==2){ c2[i+1]=v%nc; p2[i+1]=v; x2[i+1]=t->chy[k]; id2[i+1]=i; }
    memcpy(c2+i+gap,cl+j,n-j+1); memcpy(x2+i+gap,ix+j,n-j+1); memcpy(p2+i+gap,p+j,sizeof(int)*(n-j+1)); memcpy(id2+i+gap,id+j,n-j+1);
    int st; long z=fit(c2,x2,p2,n2,0,&st,TRY);
    if(st<=i&&z>=0){ t->tried++; double v=x[z]; if(v<best){ best=v; t->bestz=z; } }
    if(left>1&&i>=2) best=cuts(t,c2,x2,p2,id2,n2,left-1,i,v>=0?v:u1,v>=0?u1:u2,best); }
  return best;
}

/* returns y(node); the node is the walk p[0..m], with stabiliser list st[0..ns-1] */
static double rec(Th *t,int m,const int *st,int ns){
  t->nodes++;
  int c=t->cl[m], p=t->p[m], c0=t->cl[0]; const u8 *D0=dist_[c0]+CEN-t->p[0]+c0; double s=0; u32 col[16]; int nc2=0;
  for(int i=0;i<deg[c];i++){ int q=p+off_[c][i]; if(t->occ[q]) continue;
    int st2[MAXG], n2=0, mult=1;
    if(ns>1){ int ok=1; for(int a=0;a<ns;a++){ int v=gpi[st[a]][c][i]; if(v<i){ok=0;break;} if(v==i) st2[n2++]=st[a]; } if(!ok) continue; mult=ns/n2; }
    else { st2[0]=st[0]; n2=1; }
    int in=SZ(m+1,D0[q])<=K, insz=in; if(!in&&t->mode<ITER) continue;
    if(!push(t,m,i,q,nbc[c][i])) continue;
    if(in&&oldcut(t,m+1)){ in=0; if(t->mode<ITER) continue; }
    if(in){ t->occ[q]=m+2; double y=rec(t,m+1,st2,n2); t->occ[q]=0; s+=mult*y; if(m>=TD&&t->mode==ITER) for(int a=0;a<mult;a++) col[nc2++]=(u32)t->lastz; }
    else { t->trunc++; int a; 
      long z=fit(t->cl,t->ix,t->p,m+1,insz?0:1,&a,99);
      if(z<0){ t->miss++; continue; }
      double v=x[z]; t->bestz=z;
      if(CM&&!first&&t->nch[m+1]){ static const u8 idn[48]={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47};
        v=cuts(t,t->cl,t->ix,t->p,idn,m+1,CM,m+1,-1,-1,v); }
      s+=mult*v; for(int a=0;a<mult;a++) col[nc2++]=(u32)t->bestz; }
  }
  s*=ilam;
  int sz=SZ(m,D0[p]);
  if(m>=TD&&sz<=K0&&sz>=K0-DL){ t->land++;
    u64 r=Off[m][c0]; int cc=c0,b=deg[c0];
    for(int j=0;j<m;j++){ int v=t->ix[j]; r+=PS[m-1-j][cc][b][v]; int nb=rev_[cc][v]; cc=nbc[cc][v]; b=nb; }
    if(t->mode==COUNT) atomic_fetch_add_explicit(&cnt_[(r>>SH)+1],1,memory_order_relaxed);
    else if(t->mode==FILL){ u32 k=atomic_fetch_add_explicit(&cnt_[r>>SH],1,memory_order_relaxed); low[k]=(u32)(r&((1u<<SH)-1)); }
    else { long z=find_(r); if(z<0) t->miss++; else { double o=x[z]; if(s<FLOOR) s=FLOOR; double g=s/o; if(g>t->maxr)t->maxr=g; if(g<t->minr)t->minr=g; t->sx+=o; t->sy+=s; x[z]=(float)(frozen?s*(1+1.5e-7):s); s=x[z]; /* callers must use the stored value */
      t->lastz=z; row(t->rw,(u32)z,nc2,col); } } }
  return s;
}

typedef struct { int c0; u8 ix[MAXK]; int ns; int st[MAXG]; } Task;
static Task *tasks; static int ntask, captask; static atomic_int nextt; static int gmode;
static double sum_nodes,sum_land,sum_tr,sum_tried,sum_miss,gmax,gmin,gsx,gsy; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;

static Th* newth(void){ Th*t=calloc(1,sizeof(Th)); t->occ=calloc(GRID,1); t->stamp=calloc(GRID,4); t->stk=malloc(4*(size_t)GRID); t->minr=1e300; return t; }
static void freeth(Th*t){ free(t->occ); free(t->stamp); free(t->stk); free(t); }
static void root(Th*t,int c){ t->cl[0]=c; t->p[0]=CEN+c; t->multi[0]=0; t->nch[0]=0; t->occ[t->p[0]]=1; }
static void mk(Th*t,int m,const int*st,int ns){
  if(m==TD){ if(ntask==captask){captask=captask?2*captask:1024; tasks=realloc(tasks,captask*sizeof(Task));}
    Task*k=&tasks[ntask++]; k->c0=t->cl[0]; memcpy(k->ix,t->ix,m); k->ns=ns; memcpy(k->st,st,sizeof(int)*ns); return; }
  int c=t->cl[m],p=t->p[m];
  for(int i=0;i<deg[c];i++){ int q=p+off_[c][i]; if(t->occ[q]) continue; int st2[MAXG],n2=0,ok=1;
    for(int a=0;a<ns;a++){ int v=gpi[st[a]][c][i]; if(v<i){ok=0;break;} if(v==i) st2[n2++]=st[a]; } if(!ok) continue;
    if(!push(t,m,i,q,nbc[c][i])) continue;
    t->occ[q]=m+2; mk(t,m+1,st2,n2); t->occ[q]=0; }
}
static void *worker(void*a){ (void)a; Th*t=newth(); t->mode=gmode; t->rw=&rows[atomic_fetch_add(&nextrow,1)]; t->rw->nb=0; t->rw->used=0;
  for(;;){ int k=atomic_fetch_add(&nextt,1); if(k>=ntask) break; Task*T=&tasks[k]; root(t,T->c0);
    for(int j=0;j<TD;j++){ int c=t->cl[j],i=T->ix[j],q=t->p[j]+off_[c][i]; if(!push(t,j,i,q,nbc[c][i])) die("task"); t->occ[q]=j+2; }
    rec(t,TD,T->st,T->ns);
    for(int j=0;j<=TD;j++) t->occ[t->p[j]]=0; }
  pthread_mutex_lock(&mu); sum_nodes+=t->nodes; sum_land+=t->land; sum_tr+=t->trunc; sum_tried+=t->tried; sum_miss+=t->miss; gsx+=t->sx; gsy+=t->sy;
  if(t->maxr>gmax)gmax=t->maxr; if(t->minr<gmin)gmin=t->minr; pthread_mutex_unlock(&mu); freeth(t); return 0; }
static void *sweeper(void*a){ Rows*R=a; double sx=0,sy=0,mx=0,mn=1e300;
  for(int b=0;b<R->nb;b++){ const u32*w=R->b[b],*e=w+(b==R->nb-1?R->used:BLK); while(w<e&&*w!=~0u){ u32 z=*w&0xfffffff; int n=*w>>28; w++; double y=0; for(int i=0;i<n;i++) y+=x[w[i]]; w+=n;
      y*=ilam; if(y<FLOOR) y=FLOOR; double o=x[z],g=y/o; if(g>mx)mx=g; if(g<mn)mn=g; sx+=o; sy+=y; x[z]=(float)(frozen?y*(1+1.5e-7):y); } }
  pthread_mutex_lock(&mu); gsx+=sx; gsy+=sy; if(mx>gmax)gmax=mx; if(mn<gmin)gmin=mn; pthread_mutex_unlock(&mu); return 0; }
static void sweep(void){ gsx=gsy=0; gmax=0; gmin=1e300; ilam=1/lam; pthread_t th[64];
  for(int i=0;i<NT;i++) pthread_create(&th[i],0,sweeper,&rows[i]); for(int i=0;i<NT;i++) pthread_join(th[i],0); }
static void pass(int mode){ gmode=mode; atomic_store(&nextt,0); atomic_store(&nextrow,0);
  if(mode==ITER) for(int i=0;i<NT;i++){ for(int b=0;b<rows[i].nb;b++) free(rows[i].b[b]); rows[i].nb=0; } sum_nodes=sum_land=sum_tr=sum_tried=sum_miss=gsx=gsy=0; gmax=0; gmin=1e300; ilam=1/lam;
  pthread_t th[64]; for(int i=0;i<NT;i++) pthread_create(&th[i],0,worker,0); for(int i=0;i<NT;i++) pthread_join(th[i],0); }

static int cmp32(const void*a,const void*b){ u32 p=*(const u32*)a,q=*(const u32*)b; return (p>q)-(p<q); }

int main(int ac,char**av){
  if(ac<11) die("usage: laves_saw table K k0 [B]C TR DL threads maxiter seconds out.cert [margin]");
  setvbuf(stdout,0,_IOLBF,0);
  load(av[1]); K=atoi(av[2]); K0=atoi(av[3]); CM=atoi(av[4]); BR=CM>=10; CM%=10; TR=atoi(av[5]); DL=atoi(av[6]); NT=atoi(av[7]); int maxit=atoi(av[8]); double tlim=atof(av[9]); const char*out=av[10];
  double margin=ac>11?atof(av[11]):2e-6;
  if(K>=MAXK-1||K0>K) die("K");
  { char*e=getenv("H"); if(e) H=atoi(e); e=getenv("TRY"); if(e) TRY=atoi(e); e=getenv("A4"); if(e) A4=atoi(e); }
  RAD=4*K/(4+A4)+3; geometry(); ranks(K); double t0=now();
  TD=(K0-DL)/2-1; if(TD>8)TD=8; if(TD<0)TD=0; if(H<99){ DL=99; TD=H+2<K0/2-1?H+2:K0/2-1; if(TD>8)TD=8; }
  { Th*t=newth(); for(int c=0;c<nc;c++) if(repc[c]==c){ int st[MAXG],ns=0; for(int g=0;g<ng;g++) if(gcl[g][c]==c) st[ns++]=g;
      root(t,c); mk(t,0,st,ns); t->occ[t->p[0]]=0; } freeth(t); }
  lam=2; while((Utot>>SH)>(1ull<<28)) SH++;
  while(SH>8&&(Utot>>SH)<(1u<<20)) SH--;
  nb_=(Utot>>SH)+1; cnt_=calloc(nb_+2,4); pass(COUNT); L=(u32)sum_land;
  printf("K %d k0 %d CM %d TR %d DL %d classes %d group %d tasks %d nodes %.0f landing %u ranks %.3g shift %d  %.1fs\n",K,K0,CM+10*BR,TR,DL,nc,ng,ntask,sum_nodes,L,(double)Utot,SH,now()-t0);
  for(u64 i=1;i<=nb_+1;i++) cnt_[i]+=cnt_[i-1];
  low=malloc(4*(size_t)L+4); pass(FILL);
  bst=(u32*)cnt_; for(u64 i=nb_+1;i>0;i--) bst[i]=bst[i-1]; bst[0]=0;
  for(u64 h=0;h<nb_;h++) if(bst[h+1]-bst[h]>1) qsort(low+bst[h],bst[h+1]-bst[h],4,cmp32);
  x=malloc(4*(size_t)L+4); for(u32 i=0;i<L;i++) x[i]=1;
  double dm=0; for(int c=0;c<nc;c++) dm+=deg[c]; dm/=nc; lam=0.8*dm;
  /* outer loop: choose the best candidates for the present x (pass), then iterate the resulting matrix (sweep) */
  double prev=1e9, ell=4; int it=0, ok=0; if(L>=(1u<<28)) die("too many states");
#define SCALE() { double mx=0; for(u32 i=0;i<L;i++) if(x[i]>mx) mx=x[i]; for(u32 i=0;i<L;i++){ x[i]/=mx; if(x[i]<FLOOR) x[i]=FLOOR; } }
  /* checkpoint: after every outer step the vector and lambda are saved in <out>.ckpt; a run with the same options resumes */
  char ck[600],ck2[620]; snprintf(ck,sizeof ck,"%s.ckpt",out); snprintf(ck2,sizeof ck2,"%s.new",ck); int o0=1; long sig[8]={L,K,K0,CM+10*BR,TR,H,TRY,A4}; int save=strcmp(out,"-")!=0;
  if(save){ FILE*f=fopen(ck,"rb"); long g[8]; int oo; double la; if(f){ if(fread(g,sizeof g,1,f)==1&&!memcmp(g,sig,sizeof g)&&fread(&oo,sizeof oo,1,f)==1&&fread(&la,8,1,f)==1&&fread(x,4,L,f)==L){ o0=oo+1; lam=la; prev=1e9; printf("resumed after outer %d\n",oo); } else { for(u32 i=0;i<L;i++) x[i]=1; } fclose(f); } }
  for(int o=o0;;o++){
    first=o==1;   /* the first pass uses suffixes only: a cheap start vector */
    pass(ITER); it++; if(sum_miss>0){ printf("MISSING stored states: %.0f\n",sum_miss); return 1; }
    double np=sum_nodes, tp=now()-t0; SCALE();
    double ll=0,lg=0; int k; int last=o>=maxit||now()-t0>tlim;
    for(k=0;k<400;k++){ sweep(); it++; double g=gsy/gsx;
      if(k>=2&&fabs(log(lam/ll))>1e-10){ double e=-(log(g)-lg)/(log(lam)-log(ll)); if(e>0.8&&e<2*K) ell=0.5*ell+0.5*e; }
      ll=lam; lg=log(g); if(k>=1) lam*=pow(g,1/ell); if(k%8==7||g<0.1||g>10) SCALE();
      double tol=o<=2?1e-3:o==3?1e-4:2e-6; if(k>=6&&fabs(g-1)<tol*0.02&&gmax/gmin<1+tol*50&&gmax<1+tol) break; }
    printf("outer %d pass %.1fs lam %.8f growth %.8f ratio [%.7f, %.7f] sweeps %d ell %.2f  %.1fs\n",o,tp,lam,gsy/gsx,gmin,gmax,k,ell,now()-t0);
    if(save&&!last){ FILE*f=fopen(ck2,"wb"); if(f){ int good=fwrite(sig,sizeof sig,1,f)==1&&fwrite(&o,sizeof o,1,f)==1&&fwrite(&lam,8,1,f)==1&&fwrite(x,4,L,f)==L; good&=fclose(f)==0; if(good) rename(ck2,ck); } }
    if(last||(o>4&&prev-lam<2e-8*lam)){ /* freeze lambda slightly above the estimate and iterate until every ratio is below 1 */
      frozen=1; lam=ceil(lam*(1+margin)*1e7)/1e7; SCALE();
      for(int tries=0;tries<12&&!ok;tries++){ for(k=0;k<300;k++){ FLOOR*=1-5e-7; sweep(); it++; if(gmax<=1-2e-7){ ok=1; break; } } if(!ok) lam=ceil(lam*(1+margin*(2<<tries))*1e7)/1e7; }
      sum_nodes=np; break; }
    prev=lam;
  }
  if(!ok){ printf("NOT CONVERGED\n"); return 1; }
  printf("RESULT K %d k0 %d CM %d TR %d DL %d lambda %.7f maxratio %.9f nodes %.0f landing %u cand %.2f  %.1fs\n",K,K0,CM+10*BR,TR,DL,lam,gmax,sum_nodes,L,sum_tried/(sum_tr+1),now()-t0);
  if(strcmp(out,"-")){ /* certificate: text header, then for every stored state, in increasing order, its rank (u64) and value (float32) */
    double mx=0,mn=1e300; for(u32 i=0;i<L;i++){ if(x[i]>mx) mx=x[i]; if(x[i]<mn) mn=x[i]; }
    FILE*f=fopen(out,"wb"); u64 P=(u64)llround(lam*1e7);
    fprintf(f,"%s lambda %llu / 10000000 states %u K %d k0 %d C %d TR %d H %d TRY %d A4 %d\n",av[1],(unsigned long long)P,L,K,K0,CM+10*BR,TR,H,TRY,A4);
    for(u64 h=0;h<nb_;h++) for(u32 i=bst[h];i<bst[h+1];i++){ u64 r=(h<<SH)|low[i]; fwrite(&r,8,1,f); fwrite(&x[i],4,1,f); }
    fclose(f); remove(ck); printf("certificate %s x range %.3g\n",out,mx/mn);
  }
  return 0;
}
