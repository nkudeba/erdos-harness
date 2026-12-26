// Search program (floating point).  For a patch R and weights w (one per edge type) find the best homogeneous value p such that the
// direction  (target - p on L-types)  [lower]  or (p on L-types - source) [upper]  is a sum of local moves on R that is stochastically
// increasing on the non-crossing partitions of the terminals.  LP by dual simplex + max-flow separation.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64; typedef int64_t i64;
#define MAXE 64
#define MAXO 48
#define MAXK 14
static int nv,k,ne,no,nt,na; static char lat[16];
static int eu[MAXE],ev[MAXE],et[MAXE],eo[MAXE],osz[MAXO],oty[MAXO]; static double ncell[8]; static int isL[8]; static int aut[64][MAXK];
static double *W; // weights by type
// ---------- NC states
static u64 *skey; static int ns; static u64 *hk; static int *hv; static u64 hm;
static inline u64 mix(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;x^=x>>32;return x;}
static int hfind(u64 key){u64 h=mix(key)&hm;while(hv[h]>=0){if(hk[h]==key)return hv[h];h=(h+1)&hm;}return -1;}
static void hins(u64 key,int v){u64 h=mix(key)&hm;while(hv[h]>=0)h=(h+1)&hm;hk[h]=key;hv[h]=v;}
static u64 canon(const int*l,int n){int m[32];memset(m,-1,sizeof m);int c=0;u64 r=0;for(int i=0;i<n;i++){if(m[l[i]]<0)m[l[i]]=c++;r|=(u64)m[l[i]]<<(4*i);}return r;}
static int noncross(const int*l,int n){ // stack test
  int last[16];memset(last,-1,sizeof last);for(int i=0;i<n;i++)last[l[i]]=i;int st[16],sp=0;
  for(int i=0;i<n;i++){int c=l[i];int on=0;for(int j=0;j<sp;j++)if(st[j]==c)on=1;if(on){if(st[sp-1]!=c)return 0;}else st[sp++]=c;if(last[c]==i){if(st[sp-1]!=c)return 0;sp--;}}
  return 1;}
static int cap_s;
static void gen(int*l,int i,int mx){if(i==k){if(noncross(l,k)){if(ns==cap_s){cap_s*=2;skey=realloc(skey,8*(size_t)cap_s);}skey[ns++]=canon(l,k);}return;}
  // prune: prefix crossing check
  for(int c=0;c<=mx;c++){l[i]=c;int bad=0; // crossing in prefix: a<b<a'<b'
    if(c<mx){int p=-1;for(int j=i-1;j>=0;j--)if(l[j]==c){p=j;break;}
      for(int j=p+1;j<i&&!bad;j++)for(int q=0;q<p;q++)if(l[q]==l[j]){bad=1;break;}}
    if(!bad)gen(l,i+1,c==mx?mx+1:mx);}}
// ---------- quotient poset
static int *orb; static int nq; static int *head,*to,*rev_; static int na_; // arcs CSR
static void build(void){
  cap_s=1024;skey=malloc(8*cap_s);int l[MAXK];gen(l,0,0);
  hm=1;while(hm<(u64)ns*3)hm<<=1;hk=malloc(8*hm);hv=malloc(4*hm);memset(hv,-1,4*hm);hm--;for(int i=0;i<ns;i++)hins(skey[i],i);
  orb=malloc(4*ns);memset(orb,-1,4*ns);nq=0;
  for(int i=0;i<ns;i++)if(orb[i]<0){int a[MAXK],b[MAXK];for(int j=0;j<k;j++)a[j]=skey[i]>>(4*j)&15;
    for(int g=0;g<na;g++){for(int j=0;j<k;j++)b[aut[g][j]]=a[j];int t=hfind(canon(b,k));if(t<0){fprintf(stderr,"aut\n");exit(1);}orb[t]=nq;}
    nq++;}
}
// flow network: nodes 0..nq-1, s=nq, t=nq+1
static int nn; static int *deg,*st_; static int *ato; static i64 *acap; static int *arev; static int narc; static int *lev,*itp,*que; static i64*exs;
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
  free(pr);free(p);lev=malloc(4*nn);itp=malloc(4*nn);que=malloc(4*nn);exs=malloc(8*nn);
  fprintf(stderr,"k=%d states=%d orbits=%d uparcs=%zu\n",k,ns,nq,n);
}
#define INFC ((i64)1<<61)
static i64 *cap0; // forward marker
static char *isup; 
static void netinit(void){isup=calloc(narc,1);for(int i=0;i<nq;i++)for(int j=st_[i]+2;j<st_[i+1];j++){int b=ato[j]; (void)b;}
  // up arcs were added with ADD(a,b): the first index belongs to a (lower).  Recover: state rank = number of blocks
  int*bl=malloc(4*nq);for(int i=0;i<ns;i++){int m=0;for(int j=0;j<k;j++){int c=skey[i]>>(4*j)&15;if(c>=m)m=c+1;}bl[orb[i]]=m;}
  for(int i=0;i<nq;i++)for(int j=st_[i]+2;j<st_[i+1];j++)if(bl[ato[j]]<bl[i])isup[j]=1;free(bl);}
static int bfs(void){memset(lev,-1,4*nn);int h=0,t=0;que[t++]=nq;lev[nq]=0;while(h<t){int u=que[h++];if(u==nq+1)continue;for(int j=st_[u];j<st_[u+1];j++)if(acap[j]>0&&lev[ato[j]]<0){lev[ato[j]]=lev[u]+1;que[t++]=ato[j];}}return lev[nq+1]>=0;}
static i64 dfs(int u,i64 f){if(u==nq+1)return f;i64 s=0;for(int*j=&itp[u];*j<st_[u+1];(*j)++){int a=*j,v=ato[a];if(acap[a]>0&&lev[v]==lev[u]+1){i64 g=dfs(v,f-s<acap[a]?f-s:acap[a]);if(g>0){acap[a]-=g;acap[arev[a]]+=g;s+=g;if(s==f)return s;}}}lev[u]=-2;return s;}
// returns unsent mass; reachable set in lev>=0
static i64 maxflow(const i64*b){ // b[i] : target minus source.  b<0: source
  for(int j=0;j<narc;j++)acap[j]=isup[j]?INFC:0;i64 tot=0;
  for(int i=0;i<nq;i++){int js=st_[i];/*slot0: arc i->s reverse*/ int jf=arev[js];acap[jf]=b[i]<0?-b[i]:0;acap[js]=0;acap[st_[i]+1]=b[i]>0?b[i]:0;if(b[i]<0)tot-=b[i];}
  i64 fl=0;while(bfs()){memcpy(itp,st_,4*nn);i64 f;while((f=dfs(nq,INFC))>0)fl+=f;}
  return tot-fl;}
// ---------- distribution and derivatives
static double *DV; // nq*(1+no)
typedef struct{u64*key;double*pay;u64 mask;int n;int*occ;}HT;
static void htinit(HT*h,int logn,int pw){h->mask=((u64)1<<logn)-1;h->key=malloc(8*(h->mask+1));memset(h->key,0xff,8*(h->mask+1));h->pay=malloc(8*(h->mask+1)*pw);h->occ=malloc(4*(h->mask+1));h->n=0;}
static void htfree(HT*h){free(h->key);free(h->pay);free(h->occ);}
static double* htget(HT*h,u64 key,int pw){ if((u64)h->n*2>h->mask){HT g;int l=0;while(((u64)1<<l)<=h->mask)l++;htinit(&g,l+1,pw);for(int i=0;i<h->n;i++){u64 q=h->occ[i];double*d=htget(&g,h->key[q],pw);memcpy(d,h->pay+q*pw,8*pw);}htfree(h);*h=g;}
  u64 q=mix(key)&h->mask;while(h->key[q]!=~0ULL){if(h->key[q]==key)return h->pay+q*pw;q=(q+1)&h->mask;}h->key[q]=key;h->occ[h->n++]=q;double*d=h->pay+q*pw;memset(d,0,8*pw);return d;}
static void distr(void){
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
#define MV 50
static int n; static double (*CA)[MV]; static double*Cb; static int nc,capc; static double cc[MV]; static int bas[MV]; static double yy[MV],zz[MV];
static void addc(const double*a,double b){if(nc==capc){capc=capc?2*capc:4096;CA=realloc(CA,sizeof(double[MV])*capc);Cb=realloc(Cb,8*capc);}memcpy(CA[nc],a,8*n);Cb[nc]=b;nc++;}
static int solve(double M[MV][MV+1],int n){for(int i=0;i<n;i++){int p=i;for(int r=i;r<n;r++)if(fabs(M[r][i])>fabs(M[p][i]))p=r;if(fabs(M[p][i])<1e-13)return 0;if(p!=i)for(int c=0;c<=n;c++){double t=M[p][c];M[p][c]=M[i][c];M[i][c]=t;}
   for(int r=0;r<n;r++)if(r!=i){double f=M[r][i]/M[i][i];if(f!=0)for(int c=i;c<=n;c++)M[r][c]-=f*M[i][c];}}for(int i=0;i<n;i++)M[i][n]/=M[i][i];return 1;}
static int lp(void){ static double M[MV][MV+1];
  for(int it=0;it<20000;it++){
    for(int i=0;i<n;i++){for(int j=0;j<n;j++)M[i][j]=CA[bas[i]][j];M[i][n]=Cb[bas[i]];}
    if(!solve(M,n)){fprintf(stderr,"singular\n");return 0;}for(int i=0;i<n;i++)zz[i]=M[i][n];
    int e=-1;double bv=1e-11;for(int c=0;c<nc;c++){double s=-Cb[c];for(int j=0;j<n;j++)s+=CA[c][j]*zz[j];if(s>bv){bv=s;e=c;}}
    if(e<0)return 1;
    for(int i=0;i<n;i++){for(int j=0;j<n;j++)M[i][j]=CA[bas[j]][i];M[i][n]=cc[i];}solve(M,n);for(int i=0;i<n;i++)yy[i]=M[i][n];
    for(int i=0;i<n;i++){for(int j=0;j<n;j++)M[i][j]=CA[bas[j]][i];M[i][n]=CA[e][i];}solve(M,n);
    int lv=-1;double th=1e300;for(int i=0;i<n;i++)if(M[i][n]>1e-10){double r=(yy[i]>0?yy[i]:0)/M[i][n];if(r<th-1e-15||(r<th+1e-15&&lv>=0&&M[i][n]>M[lv][n])){th=r;lv=i;}}
    if(lv<0){fprintf(stderr,"infeasible\n");return 0;}bas[lv]=e;}
  fprintf(stderr,"lp cycling\n");return 0;}
static double *tgt; static char **pool; static int npool,cpool;
static void poolcut(int q,double*a){int pw=1+no;memset(a,0,8*MV);double nm=0;for(int i=0;i<nq;i++)if(pool[q][i])for(int o=0;o<no;o++)a[o]-=DV[(size_t)i*pw+1+o];for(int o=0;o<no;o++)nm+=fabs(a[o]);if(nm>0)for(int o=0;o<no;o++)a[o]/=nm;}
// returns best p; x in out
static double optimise(int lower,double*x,int verbose){
  distr();int pw=1+no;double chk=0;for(int i=0;i<nq;i++)chk+=DV[(size_t)i*pw];if(fabs(chk-1)>1e-9){fprintf(stderr,"mass %g\n",chk);exit(1);}
  n=no+1;nc=0;double a[MV];
  for(int i=0;i<n;i++){memset(a,0,sizeof a);a[i]=1;addc(a,i<no?3:1);a[i]=-1;addc(a,i<no?3:0);}
  for(int i=0;i<n;i++)cc[i]=1e-7*(1+0.37*((i*7919)%13))*((i&1)?1:-1);cc[no]=lower?1:-1;
  for(int i=0;i<n;i++)bas[i]=cc[i]>0?2*i:2*i+1;
  // type budgets: sum |o| x_o <= ncell_a * d_a ;  d_a = tgt_a - p*L_a (lower)  or p*L_a - tgt_a (upper)
  for(int t=0;t<nt;t++){memset(a,0,sizeof a);for(int o=0;o<no;o++)if(oty[o]==t)a[o]=osz[o];double b;if(lower){a[no]=ncell[t]*isL[t];b=ncell[t]*tgt[t];}else{a[no]=-ncell[t]*isL[t];b=-ncell[t]*tgt[t];}addc(a,b);}
  int base=nc;static int age[100000];for(int q=0;q<npool;q++){poolcut(q,a);addc(a,0);}
  i64*bb=malloc(8*nq);double*bd=malloc(8*nq);int it;double lastv=0;
  for(it=0;it<3000;it++){
    if(!lp()){free(bb);free(bd);return -1;}
    double s=0;for(int i=0;i<nq;i++){double v=0;for(int o=0;o<no;o++)v+=zz[o]*DV[(size_t)i*pw+1+o];bd[i]=v;s+=fabs(v);}
    if(s==0)break;double sc=ldexp(1,54)/s;i64 tot=0;for(int i=0;i<nq;i++){bb[i]=llround(bd[i]*sc);tot+=bb[i];}bb[orb[hfind(0)]]-=tot; // absorb rounding at top (all connected)
    i64 un=maxflow(bb);lastv=un/sc;
    if(verbose>1)fprintf(stderr,"  it %d p=%.8f viol=%.3e\n",it,zz[no],lastv);
    if(lastv<1e-10)break;
    if(npool==cpool){cpool=cpool?2*cpool:256;pool=realloc(pool,sizeof(char*)*cpool);}pool[npool]=malloc(nq);for(int i=0;i<nq;i++)pool[npool][i]=lev[i]>=0;age[npool]=0;poolcut(npool,a);npool++;addc(a,0);
  }
  if(verbose)fprintf(stderr," iters %d cuts %d viol %.1e\n",it,nc,lastv);
  for(int q=0;q<npool;q++)age[q]++;for(int i=0;i<n;i++)if(bas[i]>=base)age[bas[i]-base]=0;
  {int m=0;for(int q=0;q<npool;q++){if(age[q]>4)free(pool[q]);else{pool[m]=pool[q];age[m]=age[q];m++;}}npool=m;}
  for(int o=0;o<no;o++)x[o]=zz[o];free(bb);free(bd);return zz[no];}
static void rd(const char*fn){FILE*f=fopen(fn,"r");if(!f){perror(fn);exit(1);}
  if(fscanf(f,"%15s %d %d %d %d %d %d",lat,&nv,&k,&ne,&no,&nt,&na)!=7)exit(1);for(int i=0;i<nt;i++)if(fscanf(f,"%lf",&ncell[i])!=1)exit(1);for(int i=0;i<nt;i++)if(fscanf(f,"%d",&isL[i])!=1)exit(1);
  for(int i=0;i<ne;i++){if(fscanf(f,"%d %d %d %d",eu+i,ev+i,et+i,eo+i)!=4)exit(1);osz[eo[i]]++;oty[eo[i]]=et[i];}
  for(int g=0;g<na;g++)for(int j=0;j<k;j++)if(fscanf(f,"%d",&aut[g][j])!=1)exit(1);fclose(f);}

static void prx(const double*x){for(int o=0;o<no;o++)printf(" %.5f",x[o]);}
// subst REGION lower|upper ode N w1...     path from the solved model w1 (tau=0) towards the homogeneous point; Euler midpoint
// subst REGION lower|upper at p t w1...    single LP at (1-t)*p + t*w1
int main(int c,char**v){
  rd(v[1]);int lower=v[2][0]=='l';int vb=getenv("VB")?atoi(getenv("VB")):0;double x[MAXO],w[8],w1[8],pt[8];W=w;tgt=pt;
  build();buildnet();netinit();DV=malloc(8*(size_t)nq*(1+no));
  if(v[3][0]=='a'){double p=atof(v[4]),t=atof(v[5]);for(int i=0;i<nt;i++){w1[i]=atof(v[6+i]);w[i]=(1-t)*p*isL[i]+t*w1[i];pt[i]=w1[i];}
    double r=optimise(lower,x,vb);printf("%s %s t=%.3f p=%.6f x:",v[1],v[2],t,r);prx(x);puts("");return 0;}
  int N=atoi(v[4]);for(int i=0;i<nt;i++)w[i]=w1[i]=atof(v[5+i]);double p=0;
  for(int s=0;s<N;s++){double u=1.0-(double)s/N; // remaining fraction
    double sv[8];memcpy(sv,w,sizeof sv);memcpy(pt,w,sizeof pt);
    p=optimise(lower,x,vb);if(p<0){printf("fail\n");return 1;}
    double h=1.0/N/u; if(s<N-1){for(int i=0;i<nt;i++)w[i]=sv[i]+0.5*h*(p*isL[i]-sv[i]);memcpy(pt,w,sizeof pt);p=optimise(lower,x,vb);
      double hh=(1.0/N)/(u-0.5/N);double wm[8];memcpy(wm,w,sizeof wm);for(int i=0;i<nt;i++)w[i]=sv[i]+(1.0/N)*(p*isL[i]-wm[i])/(u-0.5/N);(void)hh;}
    if(getenv("TR")){printf("  tau=%.3f p=%.6f w:",1-u,p);for(int i=0;i<nt;i++)printf(" %.5f",w[i]);puts("");fflush(stdout);}
  }
  printf("%s %s p=%.6f\n",v[1],v[2],p);fflush(stdout);
}
