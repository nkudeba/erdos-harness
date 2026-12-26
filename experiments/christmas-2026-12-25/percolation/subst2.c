// Search program (floating point).  For a patch R and weights w (one per edge type) find the best homogeneous value p such that the
// direction  (target - p on L-types)  [lower]  or (p on L-types - source) [upper]  is a sum of local moves on R that is stochastically
// increasing on the non-crossing partitions of the terminals.  LP by dual simplex + max-flow separation.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64; typedef int64_t i64;
#define MAXE 64
#define MAXO 48
#define MAXK 14
typedef struct Reg{int nv,k,ne,no,nt,na;int eu[64],ev[64],et[64],eo[64],osz[48],oty[48];int aut[64][14];
  u64*skey;int ns;u64*hk;int*hv;u64 hm;int cap_s;int*orb;int nq;int nn,*deg,*st_,*ato,*arev,narc,*lev,*itp,*que;i64*acap;char*isup;double*DV[2];int off;char name[64];int ncf;double**CF;double eta;}Reg;
static Reg RG[6];static Reg*g=RG;static int nreg;
#define nv g->nv
#define k g->k
#define ne g->ne
#define no g->no
#define na g->na
#define eu g->eu
#define ev g->ev
#define et g->et
#define eo g->eo
#define osz g->osz
#define oty g->oty
#define aut g->aut
#define skey g->skey
#define ns g->ns
#define hk g->hk
#define hv g->hv
#define hm g->hm
#define cap_s g->cap_s
#define orb g->orb
#define nq g->nq
#define nn g->nn
#define deg g->deg
#define st_ g->st_
#define ato g->ato
#define arev g->arev
#define narc g->narc
#define lev g->lev
#define itp g->itp
#define que g->que
#define acap g->acap
#define isup g->isup
static int nt; static char lat[16];
#define NT 24
static double ncell[NT]; static int isL[NT];
static double *W; // weights by type
// ---------- NC states
static inline u64 mix(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;x^=x>>32;return x;}
static int hfind(u64 key){u64 h=mix(key)&hm;while(hv[h]>=0){if(hk[h]==key)return hv[h];h=(h+1)&hm;}return -1;}
static void hins(u64 key,int v){u64 h=mix(key)&hm;while(hv[h]>=0)h=(h+1)&hm;hk[h]=key;hv[h]=v;}
static u64 canon(const int*l,int n){int m[32];memset(m,-1,sizeof m);int c=0;u64 r=0;for(int i=0;i<n;i++){if(m[l[i]]<0)m[l[i]]=c++;r|=(u64)m[l[i]]<<(4*i);}return r;}
static int noncross(const int*l,int n){ // stack test
  int last[16];memset(last,-1,sizeof last);for(int i=0;i<n;i++)last[l[i]]=i;int st[16],sp=0;
  for(int i=0;i<n;i++){int c=l[i];int on=0;for(int j=0;j<sp;j++)if(st[j]==c)on=1;if(on){if(st[sp-1]!=c)return 0;}else st[sp++]=c;if(last[c]==i){if(st[sp-1]!=c)return 0;sp--;}}
  return 1;}
static void gen(int*l,int i,int mx){if(i==k){if(noncross(l,k)){if(ns==cap_s){cap_s*=2;skey=realloc(skey,8*(size_t)cap_s);}skey[ns++]=canon(l,k);}return;}
  // prune: prefix crossing check
  for(int c=0;c<=mx;c++){l[i]=c;int bad=0; // crossing in prefix: a<b<a'<b'
    if(c<mx){int p=-1;for(int j=i-1;j>=0;j--)if(l[j]==c){p=j;break;}
      for(int j=p+1;j<i&&!bad;j++)for(int q=0;q<p;q++)if(l[q]==l[j]){bad=1;break;}}
    if(!bad)gen(l,i+1,c==mx?mx+1:mx);}}
// ---------- quotient poset
static void build(void){
  cap_s=1024;skey=malloc(8*cap_s);int l[MAXK];gen(l,0,0);
  hm=1;while(hm<(u64)ns*3)hm<<=1;hk=malloc(8*hm);hv=malloc(4*hm);memset(hv,-1,4*hm);hm--;for(int i=0;i<ns;i++)hins(skey[i],i);
  orb=malloc(4*ns);memset(orb,-1,4*ns);nq=0;
  for(int i=0;i<ns;i++)if(orb[i]<0){int a[MAXK],b[MAXK];for(int j=0;j<k;j++)a[j]=skey[i]>>(4*j)&15;
    for(int ga=0;ga<na;ga++){for(int j=0;j<k;j++)b[aut[ga][j]]=a[j];int t=hfind(canon(b,k));if(t<0){fprintf(stderr,"aut\n");exit(1);}orb[t]=nq;}
    nq++;}
}
// flow network: nodes 0..nq-1, s=nq, t=nq+1
static void buildnet(void){
  // collect up arcs
  size_t cap=1<<20,n=0;u64*pr=malloc(8*cap);
  for(int i=0;i<ns;i++){int a[MAXK],b[MAXK];for(int j=0;j<k;j++)a[j]=skey[i]>>(4*j)&15;int m=0;for(int j=0;j<k;j++)if(a[j]>=m)m=a[j]+1;
    for(int x=0;x<m;x++)for(int y=x+1;y<m;y++){for(int j=0;j<k;j++)b[j]=a[j]==y?x:a[j];int t=hfind(canon(b,k));if(t<0)continue;
      if(n==cap){cap*=2;pr=realloc(pr,8*cap);}pr[n++]=(u64)orb[i]<<32|(u64)orb[t];}}
  // sort unique (radix by qsort)
  int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
  qsort(pr,n,8,cmp);size_t u=0;for(size_t i=0;i<n;i++)if(!u||pr[u-1]!=pr[i])pr[u++]=pr[i];n=u;
  nn=nq+2;narc=2*(int)(n+nq*2);deg=calloc(nn+1,4);
  for(size_t i=0;i<n;i++){deg[pr[i]>>32]++;deg[pr[i]&0xffffffff]++;}
  for(int i=0;i<nq;i++){deg[i]+=2;deg[nq]++;deg[nq+1]++;}
  st_=malloc(4*(nn+1));st_[0]=0;for(int i=0;i<nn;i++)st_[i+1]=st_[i]+deg[i];
  int*p=malloc(4*nn);memcpy(p,st_,4*nn);ato=malloc(4*(size_t)narc);acap=malloc(8*(size_t)narc);arev=malloc(4*(size_t)narc);
  #define ADD(a,b) {int x_=p[a]++,y_=p[b]++;ato[x_]=b;ato[y_]=a;arev[x_]=y_;arev[y_]=x_;}
  for(int i=0;i<nq;i++){ADD(nq,i);ADD(i,nq+1);} // first two slots of node i: from s (rev), to t
  for(size_t i=0;i<n;i++){int a=pr[i]>>32,b=pr[i]&0xffffffff;ADD(a,b);}
  free(pr);free(p);lev=malloc(4*nn);itp=malloc(4*nn);que=malloc(4*nn);
  fprintf(stderr,"k=%d states=%d orbits=%d uparcs=%zu\n",k,ns,nq,n);
}
#define INFC ((i64)1<<61)
static void netinit(void){isup=calloc(narc,1);for(int i=0;i<nq;i++)for(int j=st_[i]+2;j<st_[i+1];j++){int b=ato[j]; (void)b;}
  // up arcs were added with ADD(a,b): the first index belongs to a (lower).  Recover: state rank = number of blocks
  int*bl=malloc(4*nq);for(int i=0;i<ns;i++){int m=0;for(int j=0;j<k;j++){int c=skey[i]>>(4*j)&15;if(c>=m)m=c+1;}bl[orb[i]]=m;}
  for(int i=0;i<nq;i++)for(int j=st_[i]+2;j<st_[i+1];j++)if(bl[ato[j]]<bl[i])isup[j]=1;free(bl);}
static int bfs(void){memset(lev,-1,4*nn);int h=0,t=0;que[t++]=nq;lev[nq]=0;while(h<t){int u=que[h++];if(u==nq+1)continue;for(int j=st_[u];j<st_[u+1];j++)if(acap[j]>0&&lev[ato[j]]<0){lev[ato[j]]=lev[u]+1;que[t++]=ato[j];}}return lev[nq+1]>=0;}
static i64 dfs(int u,i64 f){if(u==nq+1)return f;i64 s=0;for(int*j=&itp[u];*j<st_[u+1];(*j)++){int a=*j,v=ato[a];if(acap[a]>0&&lev[v]==lev[u]+1){i64 q_=dfs(v,f-s<acap[a]?f-s:acap[a]);if(q_>0){acap[a]-=q_;acap[arev[a]]+=q_;s+=q_;if(s==f)return s;}}}lev[u]=-2;return s;}
static char*rch;static void backreach(void){rch=realloc(rch,nn);memset(rch,0,nn);int h=0,t=0;que[t++]=nq+1;rch[nq+1]=1;while(h<t){int u=que[h++];for(int j=st_[u];j<st_[u+1];j++){int v=ato[j];if(!rch[v]&&acap[arev[j]]>0){rch[v]=1;que[t++]=v;}}}}
// returns unsent mass; reachable set in lev>=0
static i64 maxflow(const i64*b){ // b[i] : target minus source.  b<0: source
  for(int j=0;j<narc;j++)acap[j]=isup[j]?INFC:0;i64 tot=0;
  for(int i=0;i<nq;i++){int js=st_[i];/*slot0: arc i->s reverse*/ int jf=arev[js];acap[jf]=b[i]<0?-b[i]:0;acap[js]=0;acap[st_[i]+1]=b[i]>0?b[i]:0;if(b[i]<0)tot-=b[i];}
  i64 fl=0;while(bfs()){memcpy(itp,st_,4*nn);i64 f;while((f=dfs(nq,INFC))>0)fl+=f;}
  return tot-fl;}
// ---------- distribution and derivatives
typedef struct{u64*key;double*pay;u64 mask;int n;int*occ;}HT;
static void htinit(HT*h,int logn,int pw){h->mask=((u64)1<<logn)-1;h->key=malloc(8*(h->mask+1));memset(h->key,0xff,8*(h->mask+1));h->pay=malloc(8*(h->mask+1)*pw);h->occ=malloc(4*(h->mask+1));h->n=0;}
static void htfree(HT*h){free(h->key);free(h->pay);free(h->occ);}
static double* htget(HT*h,u64 key,int pw){ if((u64)h->n*2>h->mask){HT gg;int l=0;while(((u64)1<<l)<=h->mask)l++;htinit(&gg,l+1,pw);for(int i=0;i<h->n;i++){u64 q=h->occ[i];double*d=htget(&gg,h->key[q],pw);memcpy(d,h->pay+q*pw,8*pw);}htfree(h);*h=gg;}
  u64 q=mix(key)&h->mask;while(h->key[q]!=~0ULL){if(h->key[q]==key)return h->pay+q*pw;q=(q+1)&h->mask;}h->key[q]=key;h->occ[h->n++]=q;double*d=h->pay+q*pw;memset(d,0,8*pw);return d;}
static void distr(double*DV){
  int pw=1+no;int act[32],na1=0;int last[64];for(int i=0;i<ne;i++)last[eu[i]]=last[ev[i]]=i;
  HT A;htinit(&A,8,pw);htget(&A,0,pw)[0]=1;
  for(int e=0;e<ne;e++){
    int old=na1;int pu=-1,pv=-1;for(int i=0;i<na1;i++){if(act[i]==eu[e])pu=i;if(act[i]==ev[e])pv=i;}
    if(pu<0){pu=na1;act[na1++]=eu[e];}if(pv<0){pv=na1;act[na1++]=ev[e];}
    if(na1>16){fprintf(stderr,"too many active\n");exit(1);}
    int rm[2],nr=0;if(last[eu[e]]==e&&eu[e]>=k)rm[nr++]=pu;if(last[ev[e]]==e&&ev[e]>=k)rm[nr++]=pv;
    double w=W[et[e]];HT B;int lg=4;while(((u64)1<<lg)<(u64)A.n*3)lg++;htinit(&B,lg,pw);
    for(int q=0;q<A.n;q++){u64 slot=A.occ[q];u64 key=A.key[slot];int l[32],m=0;for(int i=0;i<old;i++){l[i]=key>>(4*i)&15;if(l[i]>=m)m=l[i]+1;}for(int i=old;i<na1;i++)l[i]=m++;
      for(int op=0;op<2;op++){int c[32],n2=0;for(int i=0;i<na1;i++){int x=l[i];if(op&&x==l[pv])x=l[pu];int r=0;for(int z=0;z<nr;z++)if(rm[z]==i)r=1;if(!r)c[n2++]=x;}
        double f=op?w:1-w,s=op?1:-1;double*src=A.pay+slot*pw;
        double*d=htget(&B,canon(c,n2),pw);for(int z=0;z<pw;z++)d[z]+=f*src[z];d[1+eo[e]]+=s*src[0];}
    }
    htfree(&A);A=B;int n2=0;for(int i=0;i<na1;i++){int r=0;for(int z=0;z<nr;z++)if(rm[z]==i)r=1;if(!r)act[n2++]=act[i];}na1=n2;
  }
  memset(DV,0,8*(size_t)nq*pw);
  for(int q=0;q<A.n;q++){u64 slot=A.occ[q],key=A.key[slot];int l[32];for(int i=0;i<k;i++)l[act[i]]=key>>(4*i)&15;int t=hfind(canon(l,k));if(t<0){fprintf(stderr,"crossing state\n");exit(1);}
    double*d=DV+(size_t)orb[t]*pw;for(int z=0;z<pw;z++)d[z]+=A.pay[slot*pw+z];}
  htfree(&A);
}
// ---------- LP: max c.z  s.t. A z<=b
#define MV 100
typedef long double LD;
static int n; static double (*CA)[MV]; static double*Cb; static int nc,capc; static double cc[MV]; static int bas[MV]; static double zz[MV]; static LD yy[MV];
static void addc(const double*a,double b){if(nc==capc){capc=capc?2*capc:4096;CA=realloc(CA,sizeof(double[MV])*capc);Cb=realloc(Cb,8*capc);}memcpy(CA[nc],a,8*n);Cb[nc]=b;nc++;}
static LD Bi[MV][MV]; // inverse of the basis matrix (rows = tight constraints)
static int invert(void){static LD M[MV][2*MV];for(int i=0;i<n;i++)for(int j=0;j<n;j++){M[i][j]=CA[bas[i]][j];M[i][n+j]=i==j;}
  for(int i=0;i<n;i++){int p=i;for(int r=i;r<n;r++)if(fabsl(M[r][i])>fabsl(M[p][i]))p=r;if(fabsl(M[p][i])<1e-16L)return 0;if(p!=i)for(int c=0;c<2*n;c++){LD t=M[p][c];M[p][c]=M[i][c];M[i][c]=t;}
    LD d=1/M[i][i];for(int c=0;c<2*n;c++)M[i][c]*=d;for(int r=0;r<n;r++)if(r!=i){LD f=M[r][i];if(f!=0)for(int c=0;c<2*n;c++)M[r][c]-=f*M[i][c];}}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)Bi[i][j]=M[i][n+j];return 1;}
static long piv;
static int lp(void){
  if(!invert()){fprintf(stderr,"singular0\n");return 0;}
  for(int it=0;it<200000;it++){piv++;
    if(it%50==49&&!invert()){fprintf(stderr,"singular\n");return 0;}
    LD z[MV];for(int i=0;i<n;i++){z[i]=0;for(int j=0;j<n;j++)z[i]+=Bi[i][j]*Cb[bas[j]];zz[i]=z[i];}
    int e=-1;double bv=1e-12;for(int c=0;c<nc;c++){double s=-Cb[c];for(int j=0;j<n;j++)s+=CA[c][j]*zz[j];if(s>bv){bv=s;e=c;}}
    if(e<0)return 1;
    LD al[MV];for(int i=0;i<n;i++){yy[i]=0;al[i]=0;for(int j=0;j<n;j++){yy[i]+=Bi[j][i]*cc[j];al[i]+=Bi[j][i]*CA[e][j];}}
    // ratio test, prefer large pivots among near-ties
    LD th=1e300L;for(int i=0;i<n;i++)if(al[i]>1e-11L){LD r=((yy[i]>0?yy[i]:0)+1e-15L)/al[i];if(r<th)th=r;}
    int lv=-1;for(int i=0;i<n;i++)if(al[i]>1e-11L){LD r=(yy[i]>0?yy[i]:0)/al[i];if(r<=th&&(lv<0||al[i]>al[lv]))lv=i;}
    if(lv<0){fprintf(stderr,"infeasible viol %g\n",bv);return bv<1e-9;}
    // update inverse: new row e replaces row lv of B => column operations on Bi
    LD d=1/al[lv];for(int i=0;i<n;i++){LD t=Bi[i][lv]*d;for(int j=0;j<n;j++)if(j!=lv)Bi[i][j]-=t*al[j];Bi[i][lv]=t;}
    bas[lv]=e;}
  fprintf(stderr,"lp cycling\n");return 0;}
static double *tgt; static double eta=0,BX=1;
typedef struct{int r;char*up;signed char*sg;int age;}Pool; static Pool*pool;static int npool,cpool;
static int NV; // total orbit variables; variable NV = p or slack
static void poolcut(Pool*q,int pt,double*a){Reg*sv=g;g=RG+q->r;int pw=1+no;memset(a,0,8*MV);double*D=g->DV[pt];double nm=0;
  for(int i=0;i<nq;i++)if(q->up[i])for(int o=0;o<no;o++)a[g->off+o]-=D[(size_t)i*pw+1+o];
  for(int o=0;o<no;o++){a[g->off+o]*=1-eta*q->sg[o];nm+=fabs(a[g->off+o]);}if(nm>0)for(int o=0;o<no;o++)a[g->off+o]/=nm;g=sv;}
static double wpt[2][NT];static int npt;
static void setpt(int pt,const double*w){memcpy(wpt[pt],w,8*NT);W=wpt[pt];for(int r=0;r<nreg;r++){g=RG+r;if(!g->DV[pt])g->DV[pt]=malloc(8*(size_t)nq*(1+no));distr(g->DV[pt]);}}
// mode 0: variable NV is p, direction tgt -> p.  lower: budgets n_t (tgt_t - p L_t); upper: n_t (p L_t - tgt_t)
// mode 1: variable NV is slack s: budgets n_t*dd_t - s ; maximise s
static double dd[NT];
static double optimise(int lower,int mode,double*x,int verbose,double eps){
  n=NV+1;nc=0;double a[MV];
  for(int i=0;i<n;i++){memset(a,0,sizeof a);a[i]=1;addc(a,i<NV?BX:1);a[i]=-1;addc(a,i<NV?BX:(mode?1:0));}
  for(int i=0;i<n;i++)cc[i]=1e-7*(1+0.37*((i*7919)%13))*((i&1)?1:-1);cc[NV]=(lower||mode)?1:-1;
  for(int i=0;i<n;i++)bas[i]=cc[i]>0?2*i:2*i+1;
  for(int t=0;t<nt;t++){memset(a,0,sizeof a);for(int r=0;r<nreg;r++){g=RG+r;for(int o=0;o<no;o++)if(oty[o]==t)a[g->off+o]=osz[o];}double b;
    if(mode){a[NV]=1;b=ncell[t]*dd[t];}else if(lower){a[NV]=ncell[t]*isL[t];b=ncell[t]*tgt[t];}else{a[NV]=-ncell[t]*isL[t];b=-ncell[t]*tgt[t];}addc(a,b);}
  int base=nc;for(int q=0;q<npool;q++)for(int pt=0;pt<npt;pt++){poolcut(pool+q,pt,a);addc(a,0);}
  int it;double worst=0;
  for(it=0;it<5000;it++){
    if(!lp())return -9; worst=0;int added=0;
    for(int r=0;r<nreg;r++)for(int pt=0;pt<npt;pt++){g=RG+r;int pw=1+no;double*D=g->DV[pt];i64*bb=malloc(8*nq);double*bd=malloc(8*nq);double s=0;double xe[48];
      for(int o=0;o<no;o++){double z=zz[g->off+o];xe[o]=z-eta*fabs(z);}
      for(int i=0;i<nq;i++){double v=0;for(int o=0;o<no;o++)v+=xe[o]*D[(size_t)i*pw+1+o];bd[i]=v;s+=fabs(v);}
      if(s>1e-12){double sc=ldexp(1,54)/s;i64 tot=0;for(int i=0;i<nq;i++){bb[i]=llround(bd[i]*sc);tot+=bb[i];}bb[orb[hfind(0)]]-=tot;
        double v=maxflow(bb)/sc;if(v>worst)worst=v;
        if(v>eps){if(npool==cpool){cpool=cpool?2*cpool:256;pool=realloc(pool,sizeof(Pool)*cpool);}Pool*q=pool+npool++;q->r=r;q->age=0;q->up=malloc(nq);q->sg=malloc(no);
          for(int i=0;i<nq;i++)q->up[i]=lev[i]>=0;for(int o=0;o<no;o++)q->sg[o]=zz[g->off+o]>0?1:zz[g->off+o]<0?-1:0;
          for(int p2=0;p2<npt;p2++){poolcut(q,p2,a);addc(a,0);}added=1;
          if(npool+1<cpool){backreach();int df=0;for(int i=0;i<nq;i++)if((!rch[i])!=pool[npool-1].up[i])df++;if(df){Pool*q2=pool+npool++;*q2=pool[npool-2];q2->up=malloc(nq);q2->sg=malloc(no);memcpy(q2->sg,pool[npool-2].sg,no);for(int i=0;i<nq;i++)q2->up[i]=!rch[i];
            for(int p2=0;p2<npt;p2++){poolcut(q2,p2,a);addc(a,0);}}}}}
      free(bb);free(bd);}
    if(verbose>1)fprintf(stderr,"  it %d v=%.8f viol=%.3e\n",it,zz[NV],worst);
    if(!added)break;}
  if(verbose)fprintf(stderr," iters %d cuts %d viol %.1e v=%.7f piv %ld t=%.1f\n",it,nc,worst,zz[NV],piv,clock()/1e6);
  for(int q=0;q<npool;q++)pool[q].age++;for(int i=0;i<n;i++)if(bas[i]>=base)pool[(bas[i]-base)/npt].age=0;
  int m=0;for(int q=0;q<npool;q++){if(pool[q].age>6){free(pool[q].up);free(pool[q].sg);}else pool[m++]=pool[q];}npool=m;
  for(int o=0;o<NV;o++)x[o]=zz[o];return zz[NV];}
static void rd(const char*fn){FILE*f=fopen(fn,"r");if(!f){perror(fn);exit(1);}snprintf(g->name,64,"%s",fn);
  if(fscanf(f,"%15s %d %d %d %d %d %d",lat,&nv,&k,&ne,&no,&nt,&na)!=7)exit(1);for(int i=0;i<nt;i++)if(fscanf(f,"%lf",&ncell[i])!=1)exit(1);for(int i=0;i<nt;i++)if(fscanf(f,"%d",&isL[i])!=1)exit(1);
  for(int i=0;i<ne;i++){if(fscanf(f,"%d %d %d %d",eu+i,ev+i,et+i,eo+i)!=4)exit(1);osz[eo[i]]++;oty[eo[i]]=et[i];}
  for(int ga=0;ga<na;ga++)for(int j=0;j<k;j++)if(fscanf(f,"%d",&aut[ga][j])!=1)exit(1);fclose(f);}

// ---------- certificate mode
// path file:  D nt M  then M+1 rows of integer weights (row 0 = stochastically smallest model).  Segment sg uses rows sg, sg+1.
// On the segment the measure sum_e delta_e d/dw_e P has Bernstein coefficients c_0..c_n (n=|E(R)|-1), or is replaced by its interpolant at
// m+1 equispaced points with a relative error eta that is charged to the budgets.
static void coef_full(const double*a,const double*b){ // exact polynomial: coefficient of z^j in prod (a_f + b_f z) = C(n,j) * Bernstein coefficient
  int N=ne-1;g->ncf=N+1;g->eta=0;g->CF=malloc(sizeof(double*)*(N+1));for(int j=0;j<=N;j++)g->CF[j]=calloc((size_t)nq*(1+no),8);
  for(int o0=0;o0<no;o0+=4){int m=no-o0<4?no-o0:4;int L=ne+1;int pw=(1+m)*L;
    int act[32],na1=0;int last[64];for(int i=0;i<ne;i++)last[eu[i]]=last[ev[i]]=i;
    HT A;htinit(&A,8,pw);htget(&A,0,pw)[0]=1;
    for(int e=0;e<ne;e++){
      int old=na1;int pu=-1,pv=-1;for(int i=0;i<na1;i++){if(act[i]==eu[e])pu=i;if(act[i]==ev[e])pv=i;}
      if(pu<0){pu=na1;act[na1++]=eu[e];}if(pv<0){pv=na1;act[na1++]=ev[e];}
      int rm[2],nr=0;if(last[eu[e]]==e&&eu[e]>=k)rm[nr++]=pu;if(last[ev[e]]==e&&ev[e]>=k)rm[nr++]=pv;
      HT B;int lg=4;while(((u64)1<<lg)<(u64)A.n*3)lg++;htinit(&B,lg,pw);int oi=eo[e]-o0;
      for(int q=0;q<A.n;q++){u64 slot=A.occ[q];u64 key=A.key[slot];int l[32],mm=0;for(int i=0;i<old;i++){l[i]=key>>(4*i)&15;if(l[i]>=mm)mm=l[i]+1;}for(int i=old;i<na1;i++)l[i]=mm++;
        for(int op=0;op<2;op++){int c[32],n2=0;for(int i=0;i<na1;i++){int x=l[i];if(op&&x==l[pv])x=l[pu];int r=0;for(int z=0;z<nr;z++)if(rm[z]==i)r=1;if(!r)c[n2++]=x;}
          double fa=op?a[et[e]]:1-a[et[e]],fb=op?b[et[e]]:1-b[et[e]],sg=op?1:-1;double*d=htget(&B,canon(c,n2),pw);double*src=A.pay+slot*pw;
          for(int z=0;z<=m;z++){double*x=src+z*L,*y=d+z*L;for(int j=0;j<=e&&j<L-1;j++){y[j]+=fa*x[j];y[j+1]+=fb*x[j];}}
          if(oi>=0&&oi<m){double*y=d+(1+oi)*L;for(int j=0;j<=e;j++)y[j]+=sg*src[j];}}
      }
      htfree(&A);A=B;int n2=0;for(int i=0;i<na1;i++){int r=0;for(int z=0;z<nr;z++)if(rm[z]==i)r=1;if(!r)act[n2++]=act[i];}na1=n2;
    }
    for(int q=0;q<A.n;q++){u64 slot=A.occ[q],key=A.key[slot];int l[32];for(int i=0;i<k;i++)l[act[i]]=key>>(4*i)&15;int t=hfind(canon(l,k));
      for(int z=0;z<m;z++){double C=1;for(int j=0;j<=N;j++){g->CF[j][(size_t)orb[t]*(1+no)+1+o0+z]+=A.pay[slot*pw+(1+z)*L+j]/C;C=C*(N-j)/(j+1);}}}
    htfree(&A);}
}
static void coef_interp(const double*a,const double*b,int m){
  // nodes s_i=i/m on [0,1]; M = Bernstein collocation inverse
  double V[12][24];for(int i=0;i<=m;i++){double s=(double)i/m,C=1;for(int j=0;j<=m;j++){V[i][j]=C*pow(s,j)*pow(1-s,m-j);C=C*(m-j)/(j+1);}for(int j=0;j<=m;j++)V[i][m+1+j]=i==j;}
  for(int i=0;i<=m;i++){int p=i;for(int r=i;r<=m;r++)if(fabs(V[r][i])>fabs(V[p][i]))p=r;for(int c=0;c<2*m+2;c++){double t=V[p][c];V[p][c]=V[i][c];V[i][c]=t;}double d=V[i][i];for(int c=0;c<2*m+2;c++)V[i][c]/=d;for(int r=0;r<=m;r++)if(r!=i){double f=V[r][i];for(int c=0;c<2*m+2;c++)V[r][c]-=f*V[i][c];}}
  size_t sz=(size_t)nq*(1+no);g->ncf=m+1;g->CF=malloc(sizeof(double*)*(m+1));for(int j=0;j<=m;j++)g->CF[j]=calloc(sz,8);double*T=malloc(sz*8);double w[NT];W=w;
  for(int i=0;i<=m;i++){for(int t=0;t<nt;t++)w[t]=a[t]+(b[t]-a[t])*i/m;distr(T);for(int j=0;j<=m;j++){double c=V[j][m+1+i];for(size_t z=0;z<sz;z++)g->CF[j][z]+=c*T[z];}}free(T);
  // relative error: h^{m+1} m!/4 * e_{m+1}(x) * prod(1+x)/(1-x), h=2/m, x_f=|b-a|/2/min(mid,1-mid)
  double E[16]={1},P=1,Q=1;for(int e=0;e<ne;e++){double md=(a[et[e]]+b[et[e]])/2,h=fabs(a[et[e]]-b[et[e]])/2,q=md<1-md?md:1-md,x=h/q;P*=1+x;Q*=1-x;for(int j=m+1;j>0;j--)E[j]+=x*E[j-1];}
  double f=1;for(int j=1;j<=m;j++)f*=j;g->eta=pow(2.0/m,m+1)*f/4*E[m+1]*P/Q;
}
static void certcut(Pool*q,double*a){Reg*sv=g;g=RG+q->r;int pw=1+no;memset(a,0,8*MV);double*D=g->CF[(int)q->sg[0]];double nm=0;
  for(int i=0;i<nq;i++)if(q->up[i])for(int o=0;o<no;o++)a[g->off+o]-=D[(size_t)i*pw+1+o];
  for(int o=0;o<no;o++)nm+=fabs(a[g->off+o]);if(nm>0)for(int o=0;o<no;o++)a[g->off+o]/=nm;g=sv;}
static int budget(void){ // convex budgets sum |o| (x+eta|x|) + s <= n d
  double a[MV];int add=0;for(int t=0;t<nt;t++){memset(a,0,sizeof a);double v=0;for(int r=0;r<nreg;r++){g=RG+r;for(int o=0;o<no;o++)if(oty[o]==t){int z=g->off+o;a[z]=osz[o]*(1+g->eta*(zz[z]>0?1:-1));v+=a[z]*zz[z];}}a[NV]=ncell[t];v+=ncell[t]*zz[NV];double b=ncell[t]*dd[t];if(v>b+1e-11){addc(a,b);add=1;}}return add;}
static i64 above(u64 key,int q){ // a member of orbit q obtained from the partition key by merging two blocks
  int a[MAXK],b[MAXK],m=0;for(int j=0;j<k;j++){a[j]=key>>(4*j)&15;if(a[j]>=m)m=a[j]+1;}
  for(int x=0;x<m;x++)for(int y=x+1;y<m;y++){for(int j=0;j<k;j++)b[j]=a[j]==y?x:a[j];u64 c=canon(b,k);int t=hfind(c);if(t>=0&&orb[t]==q)return (i64)c;}
  fprintf(stderr,"above\n");exit(1);}
static int cert(int c,char**v,int vb){ // reg cert PATH seg m OUT sbox
  FILE*f=fopen(v[3],"r");long DD;int n1,M;if(!f||fscanf(f,"%ld %d %d",&DD,&n1,&M)!=3||n1!=nt){fprintf(stderr,"path\n");return 1;}
  int sg0=atoi(v[4]),sg1=strchr(v[4],'-')?atoi(strchr(v[4],'-')+1):sg0,m=atoi(v[5]);static double RW[400][NT];double*A,*B;for(int r=0;r<=M;r++)for(int t=0;t<nt;t++){long x;if(fscanf(f,"%ld",&x)!=1)return 1;RW[r][t]=(double)x/DD;}fclose(f);
  int allok=1,dir=sg1>=sg0?1:-1;char pfn[256];snprintf(pfn,256,"%s.pool",v[6]);
  {FILE*pf=fopen(pfn,"rb");int h[3];if(pf&&nreg==1&&fread(h,4,3,pf)==3&&h[1]==(g=RG,nq)&&h[2]==(g=RG,nv)){for(int q=0;q<h[0];q++){char*u=malloc(h[1]);if(fread(u,1,h[1],pf)!=(size_t)h[1]){free(u);break;}if(npool==cpool){cpool=cpool?2*cpool:256;pool=realloc(pool,sizeof(Pool)*cpool);}Pool*z=pool+npool++;memset(z,0,sizeof*z);z->up=u;z->sg=malloc(1);z->sg[0]=0;}fprintf(stderr,"loaded %d cuts\n",npool);}if(pf)fclose(pf);}
  for(int sg=sg0;dir*(sg1-sg)>=0;sg+=dir){A=RW[sg];B=RW[sg+1];double T0=clock()/1e6;
  double sbox=atof(v[7]);static char base[200];snprintf(base,200,"%s",v[6]);{char*u=strrchr(base,'/');u=strchr(u?u:base,'_');if(u)*u=0;}for(int t=0;t<nt;t++)dd[t]=B[t]-A[t];
  for(int r=0;r<nreg;r++){g=RG+r;if(m>=ne-1||m==0)coef_full(A,B);else coef_interp(A,B,m);if(vb)fprintf(stderr,"region %s coefs %d eta %.3e t=%.1f\n",g->name,g->ncf,g->eta,clock()/1e6);}
  n=NV+1;nc=0;double a[MV];for(int i=0;i<n;i++){memset(a,0,sizeof a);a[i]=1;addc(a,i<NV?BX:sbox);a[i]=-1;addc(a,i<NV?BX:1);}
  for(int i=0;i<n;i++)cc[i]=1e-7*(1+0.37*((i*7919)%13))*((i&1)?1:-1);cc[NV]=1;for(int i=0;i<n;i++)bas[i]=cc[i]>0?2*i:2*i+1;
  for(int t=0;t<nt;t++){memset(a,0,sizeof a);for(int r=0;r<nreg;r++){g=RG+r;for(int o=0;o<no;o++)if(oty[o]==t)a[g->off+o]=osz[o];}a[NV]=ncell[t];addc(a,ncell[t]*dd[t]);}
  int tot=0;for(int r=0;r<nreg;r++)tot+=RG[r].ncf;int clean=0,r=0,j=0,it=0;double viol=0;
  if(!lp())return 1;
  // cut vectors of the retained upsets at every coefficient of this segment
  int np0=npool,mc=0;for(int q=0;q<nreg;q++)if(RG[q].ncf>mc)mc=RG[q].ncf;double*cv=malloc(sizeof(double)*((size_t)np0*mc+1)*n);
  for(int q=0;q<np0;q++)for(int j2=0;j2<RG[pool[q].r].ncf;j2++){pool[q].sg[0]=j2;certcut(pool+q,a);memcpy(cv+((size_t)q*mc+j2)*n,a,8*n);}
  int bad_=0;
  while(clean<tot){ it++;
    while(budget())if(!lp())return 1;
    for(;;){int add=0;for(int q=0;q<np0;q++){double wz=1e-9;int wj=-1;for(int j2=0;j2<RG[pool[q].r].ncf;j2++){double*c_=cv+((size_t)q*mc+j2)*n,z=0;for(int i=0;i<n;i++)z+=c_[i]*zz[i];if(z>wz){wz=z;wj=j2;}}
        if(wj>=0){memset(a,0,sizeof a);memcpy(a,cv+((size_t)q*mc+wj)*n,8*n);addc(a,0);add++;}}
      if(!add)break;if(!lp())return 1;while(budget())if(!lp())return 1;}

    g=RG+r;int pw=1+no;double*D=g->CF[j];i64*bb=malloc(8*nq);double*bd=malloc(8*nq);double s=0;
    for(int i=0;i<nq;i++){double q=0;for(int o=0;o<no;o++)q+=zz[g->off+o]*D[(size_t)i*pw+1+o];bd[i]=q;s+=fabs(q);}
    int bad=0;if(s>1e-13){double sc=ldexp(1,54)/s;i64 t=0;for(int i=0;i<nq;i++){bb[i]=llround(bd[i]*sc);t+=bb[i];}bb[orb[hfind(0)]]-=t;
      viol=maxflow(bb)/sc;if(viol>1e-10){bad=1;if(npool==cpool){cpool=cpool?2*cpool:256;pool=realloc(pool,sizeof(Pool)*cpool);}Pool*q=pool+npool++;q->r=r;q->up=malloc(nq);q->sg=malloc(1);q->sg[0]=j;for(int i=0;i<nq;i++)q->up[i]=lev[i]>=0;certcut(q,a);addc(a,0);
        // the same upset at the other coefficients, if violated there too
        for(int j2=0;j2<g->ncf;j2++)if(j2!=j){q->sg[0]=j2;certcut(q,a);double z=0;for(int i=0;i<n;i++)z+=a[i]*zz[i];if(z>1e-9)addc(a,0);}q->sg[0]=j;
      }}
    free(bb);free(bd);
    if(vb>1)fprintf(stderr,"it %d r%d j%d s=%.3e viol %.2e cuts %d t=%.1f\n",it,r,j,zz[NV],viol,nc,clock()/1e6);
    if(bad){clean=0;if(!lp())return 1;}else{clean++;if(++j==g->ncf){j=0;r=(r+1)%nreg;}}
  }
  free(cv);if(bad_)goto nextseg;
  // round, write
  {
  const double U=getenv("UNIT")?atof(getenv("UNIT")):1e7;const double kap=2/U;char fn[256];snprintf(fn,256,"%s.%d.txt",base,sg);FILE*o1=fopen(fn,"w");fprintf(o1,"seg %d m %d slack %.6e nreg %d uniform\n",sg,m,zz[NV],nreg);
  static double X[MV];for(int i=0;i<NV;i++)X[i]=llround((zz[i]+kap)*U);
  int ok=zz[NV]>-1e-7;
  // the rounded integers must still respect the budgets (kap is paid once per patch edge, several times per cell edge)
  for(int t=0;t<nt;t++){double q=0;for(int r=0;r<nreg;r++){g=RG+r;for(int o=0;o<no;o++)if(oty[o]==t)q+=osz[o]*(X[g->off+o]+g->eta*fabs(X[g->off+o]))/U;}if(q>ncell[t]*dd[t]-1e-10){ok=0;printf("seg %d type %d: rounded budget exceeded by %.2e\n",sg,t,q-ncell[t]*dd[t]);}}
  for(int r=0;r<nreg;r++){g=RG+r;fprintf(o1,"region %s ncf %d eta %.6e delta",g->name,g->ncf,g->eta);for(int o=0;o<no;o++)fprintf(o1," %.0f",X[g->off+o]);fprintf(o1,"\n");
    u64*rep=malloc(8*nq);for(int i=ns-1;i>=0;i--)rep[orb[i]]=skey[i];int pw=1+no;i64*bb=malloc(8*nq);int bot=-1;{int l[MAXK];for(int i=0;i<k;i++)l[i]=i;bot=orb[hfind(canon(l,k))];}
    for(int j=0;j<g->ncf;j++){double*D=g->CF[j];i64 t=0;double s=0;for(int i=0;i<nq;i++){double q=0;for(int o=0;o<no;o++)q+=X[g->off+o]/U*D[(size_t)i*pw+1+o];s+=fabs(q);}int ex=54-(int)ceil(log2(s));double sc=ldexp(1,ex);
      for(int i=0;i<nq;i++){double q=0,qa=0;for(int o=0;o<no;o++){double z=X[g->off+o]/U*D[(size_t)i*pw+1+o];q+=z;qa+=fabs(z);}bb[i]=(i64)floor(q*sc-qa*sc*1e-10*(j>=0)-1e3);if(i!=bot)t+=bb[i];}bb[bot]=-t;
      i64 un=maxflow(bb);if(un){ok=0;fprintf(stderr,"seg %d coefficient %d: unsent %.3e\n",sg,j,un/sc);}
      snprintf(fn,256,"%s.%d.%d.%d.bin",base,sg,r,j);FILE*o2=fopen(fn,"wb");i64 hd[2]={ex,0};long cnt=0;for(int i=0;i<nq;i++)for(int a_=st_[i]+2;a_<st_[i+1];a_++)if(isup[a_]&&acap[arev[a_]]>0)cnt++;hd[1]=cnt;fwrite(hd,8,2,o2);
      for(int i=0;i<nq;i++)for(int a_=st_[i]+2;a_<st_[i+1];a_++)if(isup[a_]&&acap[arev[a_]]>0){i64 q[3]={(i64)rep[i],above(rep[i],ato[a_]),acap[arev[a_]]};fwrite(q,8,3,o2);}fclose(o2);}
    free(rep);free(bb);}
  fprintf(o1,"ok %d\n",ok);fclose(o1);printf("seg %d OK=%d slack %.3e it %d cuts %d t=%.0f\n",sg,ok,zz[NV],it,nc,clock()/1e6-T0);fflush(stdout);allok&=ok;}
  nextseg:if(nreg==1){char tn[270];snprintf(tn,270,"%s.tmp",pfn);FILE*pf=fopen(tn,"wb");int q0=npool>900?npool-900:0,h[3]={npool-q0,(g=RG,nq),(g=RG,nv)};fwrite(h,4,3,pf);for(int q=q0;q<npool;q++)fwrite(pool[q].up,1,(g=RG,nq),pf);fclose(pf);rename(tn,pfn);}
  for(int r=0;r<nreg;r++){for(int j=0;j<RG[r].ncf;j++)free(RG[r].CF[j]);free(RG[r].CF);}
  }return !allok;}
static double etaof(const double*wa,const double*wb){ // chord lemma constant, max over regions
  double best=0;for(int r=0;r<nreg;r++){g=RG+r;double X=0,P=1,Q=1;for(int e=0;e<ne;e++){double m=(wa[et[e]]+wb[et[e]])/2,h=fabs(wa[et[e]]-wb[et[e]])/2,q=m<1-m?m:1-m;double z=h/q;X+=z;P*=1+z;Q*=1-z;}
    double v=X*X*P/(2*Q);if(v>best)best=v;}return best;}
// usage: subst2 reg1[,reg2..] lower|upper N w1...        (env CERT=file writes the certificate path; TR=1 trace)
int main(int c,char**v){
  int vb=getenv("VB")?atoi(getenv("VB")):0;if(getenv("BX"))BX=atof(getenv("BX"));char*s=strtok(v[1],",");while(s){g=RG+nreg;char fn[128];snprintf(fn,128,"reg/%s.reg",s);rd(fn);g->off=NV;NV+=no;nreg++;build();buildnet();netinit();s=strtok(0,",");}
  if(v[2][0]=='c')return cert(c,v,vb);
  int lower=v[2][0]=='l';int N=atoi(v[3]);double w[NT]={0},pt[NT],x[MV];for(int i=0;i<nt;i++)w[i]=atof(v[4+i]);tgt=pt;double p=0;
  char*cf=getenv("CERT");double pw_=getenv("PW")?atof(getenv("PW")):1; double eps=getenv("EPS")?atof(getenv("EPS")):1e-9;
  if(!cf){ for(int st=0;st<N;st++){double u=1.0-(double)st/N;double sv[NT];memcpy(sv,w,8*NT);memcpy(pt,w,8*NT);npt=1;
      setpt(0,w);p=optimise(lower,0,x,vb,eps);if(p<-1){printf("fail\n");return 1;}
      if(st<N-1){double h=1.0/N/u;for(int i=0;i<nt;i++)w[i]=sv[i]+0.5*h*(p*isL[i]-sv[i]);memcpy(pt,w,8*NT);setpt(0,w);p=optimise(lower,0,x,vb,eps);if(p<-1){printf("fail\n");return 1;}
        double wm[NT];memcpy(wm,w,8*NT);for(int i=0;i<nt;i++)w[i]=sv[i]+(1.0/N)*(p*isL[i]-wm[i])/(u-0.5/N);}
      if(getenv("TR")){printf("  tau=%.3f p=%.6f w:",1-u,p);for(int i=0;i<nt;i++)printf(" %.5f",w[i]);puts("");fflush(stdout);}}
    printf("%s %s [",v[1],v[2]);for(int r=0;r<nreg;r++)printf("%s ",RG[r].name);printf("] w1");for(int i=4;i<4+nt;i++)printf(" %s",v[i]);printf(" p=%.6f\n",p);return 0;}
  return 0;
}
