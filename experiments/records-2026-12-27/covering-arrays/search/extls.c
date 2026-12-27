/* Add ONE column and e rows to a strength-3 covering array B (N x k over v symbols) by focused local search.
   Base entries stay fixed; variables are the new column's entries on base rows (z) and the e extra rows (all k+1
   entries).  Items: (pair i<j of old columns, a, b, c) must be shown on (i, j, new) by some row.
   usage: extls base.txt v e seconds seed out.txt [init]  (init: last column of base.txt is the initial new column) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXK 128
#define MAXN 4096
#define MAXE 512
static int N,k,v,v3,e,np;
static unsigned char B[MAXN][MAXK], z[MAXN], W[MAXE][MAXK+1];
static int pid[MAXK][MAXK], PI[MAXK*MAXK/2][2];
static int *cnt,*pos,*unc,nunc;
static int **rowsof; static int *nrowsof; /* rowsof[pair*v*v + a*v+b] */
static unsigned long long rs;
static unsigned char zb[MAXN], Wb[MAXE][MAXK+1];
static void rebuild_counts(void);
static inline unsigned long long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline void addu(int id){ if(pos[id]<0){ pos[id]=nunc; unc[nunc++]=id; } }
static inline void delu(int id){ int p=pos[id]; if(p>=0){ int l=unc[--nunc]; unc[p]=l; pos[l]=p; pos[id]=-1; } }
static inline int item(int p,int a,int b,int c){ return p*v3+(a*v+b)*v+c; }
static inline void inc(int id){ if(cnt[id]++==0) delu(id); }
static inline void dec(int id){ if(--cnt[id]==0) addu(id); }
static int dz(int r,int s){ int o=z[r],d=0; if(o==s) return 0; for(int p=0;p<np;p++){ int i=PI[p][0],j=PI[p][1];
    if(cnt[item(p,B[r][i],B[r][j],o)]==1) d++; if(cnt[item(p,B[r][i],B[r][j],s)]==0) d--; } return d; }
static void sz(int r,int s){ int o=z[r]; if(o==s) return; for(int p=0;p<np;p++){ int i=PI[p][0],j=PI[p][1];
    dec(item(p,B[r][i],B[r][j],o)); inc(item(p,B[r][i],B[r][j],s)); } z[r]=s; }
/* extra row cell change: apply with counts */
static void sw(int w,int c,int s){ int o=W[w][c]; if(o==s) return;
  if(c==k){ for(int p=0;p<np;p++){ int i=PI[p][0],j=PI[p][1]; dec(item(p,W[w][i],W[w][j],o)); inc(item(p,W[w][i],W[w][j],s)); } }
  else { for(int j=0;j<k;j++){ if(j==c) continue; int p=c<j?pid[c][j]:pid[j][c];
      int a=c<j?o:W[w][j], b=c<j?W[w][j]:o; dec(item(p,a,b,W[w][k]));
      a=c<j?s:W[w][j]; b=c<j?W[w][j]:s; inc(item(p,a,b,W[w][k])); } }
  W[w][c]=s; }
static long ni_g;
static void rebuild_counts(void){
  memset(cnt,0,sizeof(int)*ni_g);
  for(int p=0;p<np;p++){ int i=PI[p][0],j=PI[p][1];
    for(int r=0;r<N;r++) cnt[item(p,B[r][i],B[r][j],z[r])]++;
    for(int w=0;w<e;w++) cnt[item(p,W[w][i],W[w][j],W[w][k])]++; }
  for(long x=0;x<ni_g;x++) pos[x]=-1; nunc=0; for(long x=0;x<ni_g;x++) if(!cnt[x]) addu(x);
}
int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage: extls base.txt v e seconds seed out.txt\n"); return 2; }
  v=atoi(argv[2]); e=atoi(argv[3]); double secs=atof(argv[4]); rs=strtoull(argv[5],0,10)*0x9E3779B97F4A7C15ULL+11; char*out=argv[6]; v3=v*v*v;
  FILE*f=fopen(argv[1],"r"); if(!f){ perror("base"); return 2; } char line[1<<16]; N=0; k=0;
  while(fgets(line,sizeof line,f)){ if(line[0]=='#'||line[0]=='\n') continue; char*p=line; int c=0;
    while(*p){ while(*p==' '||*p=='\t') p++; if(*p<'0'||*p>'9') break; B[N][c++]=strtol(p,&p,10); } if(k==0) k=c; N++; } fclose(f);
  int init = (argc>7 && strcmp(argv[7],"init")==0); if(init) k--;
  int NBfile = (init && argc>8) ? atoi(argv[8]) : 0;   /* rows >= NB of the file are initial extra rows */
  if(NBfile>0){ e = N-NBfile; if(e>MAXE){ fprintf(stderr,"too many rows\n"); return 2; } for(int w=0;w<e;w++) for(int c=0;c<=k;c++) W[w][c]=B[NBfile+w][c]; N=NBfile; }
  np=0; for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){ pid[i][j]=np; PI[np][0]=i; PI[np][1]=j; np++; }
  long ni=(long)np*v3; ni_g=ni; cnt=calloc(ni,sizeof(int)); pos=malloc(sizeof(int)*ni); unc=malloc(sizeof(int)*ni);
  rowsof=malloc(sizeof(int*)*np*v*v); nrowsof=calloc(np*v*v,sizeof(int));
  for(int p=0;p<np;p++) for(int r=0;r<N;r++) nrowsof[p*v*v+B[r][PI[p][0]]*v+B[r][PI[p][1]]]++;
  for(int x=0;x<np*v*v;x++){ rowsof[x]=malloc(sizeof(int)*(nrowsof[x]+1)); nrowsof[x]=0; }
  for(int p=0;p<np;p++) for(int r=0;r<N;r++){ int x=p*v*v+B[r][PI[p][0]]*v+B[r][PI[p][1]]; rowsof[x][nrowsof[x]++]=r; }

  if(init){ for(int r=0;r<N;r++) z[r]=B[r][k]; } else for(int r=0;r<N;r++) z[r]=rnd()%v;
  if(NBfile==0) for(int w=0;w<e;w++) for(int c=0;c<=k;c++) W[w][c]=rnd()%v;
  for(int p=0;p<np;p++){ int i=PI[p][0],j=PI[p][1];
    for(int r=0;r<N;r++) cnt[item(p,B[r][i],B[r][j],z[r])]++;
    for(int w=0;w<e;w++) cnt[item(p,W[w][i],W[w][j],W[w][k])]++; }
  for(long x=0;x<ni;x++) pos[x]=-1; nunc=0; for(long x=0;x<ni;x++) if(!cnt[x]) addu(x);
  printf("base N=%d k=%d v=%d, +1 column +%d rows: items %ld, uncovered at start %d\n",N,k,v,e,ni,nunc); fflush(stdout);
  static long tz[MAXN], tw[MAXE]; long it=0; int best=nunc; time_t T0=time(0); long lastrep=0;
  int beste=-1;
  for(;;){
    if(nunc==0){
      /* save, then drop the extra row with the fewest uniquely covered items and continue */
      FILE*g=fopen(out,"w"); fprintf(g,"# CA(%d;3,%d,%d): base %s + 1 column + %d rows by local search (extls)\n",N+e,k+1,v,argv[1],e);
      for(int r=0;r<N;r++){ for(int c2=0;c2<k;c2++) fprintf(g,"%d ",B[r][c2]); fprintf(g,"%d\n",z[r]); }
      for(int w=0;w<e;w++){ for(int c2=0;c2<=k;c2++) fprintf(g,"%s%d",c2?" ":"",W[w][c2]); fprintf(g,"\n"); } fclose(g);
      beste=e; printf("FOUND N=%d k=%d v=%d (e=%d) it=%ld %.0fs\n",N+e,k+1,v,e,it,difftime(time(0),T0)); fflush(stdout);
      if(e==0) break;
      int bw=0,bu=1<<30; for(int w=0;w<e;w++){ int u=0; for(int p=0;p<np;p++){ if(cnt[item(p,W[w][PI[p][0]],W[w][PI[p][1]],W[w][k])]==1) u++; } if(u<bu){bu=u;bw=w;} }
      for(int p=0;p<np;p++) dec(item(p,W[bw][PI[p][0]],W[bw][PI[p][1]],W[bw][k]));
      memcpy(W[bw],W[e-1],k+1); tw[bw]=tw[e-1]; e--; best=nunc; memcpy(zb,z,N); for(int w=0;w<e;w++) memcpy(Wb[w],W[w],k+1);
      printf("  dropped a row (unique %d), now e=%d, uncovered %d\n",bu,e,nunc); fflush(stdout);
    }
    it++;
    if((it&255)==0){ double el=difftime(time(0),T0); if(el>secs) goto done; if(el-lastrep>=30){ lastrep=el; printf("  %.0fs it=%ld unc=%d best=%d\n",el,it,nunc,best); fflush(stdout);} }
    int id=unc[rnd()%nunc]; int p=id/v3, u=id%v3, a=u/(v*v), b=(u/v)%v, c=u%v; int i=PI[p][0], j=PI[p][1];
    int bd=1<<30, bk=-1, bx=-1, nb=0;
    int L=p*v*v+a*v+b;
    for(int q=0;q<nrowsof[L];q++){ int r=rowsof[L][q]; int d=dz(r,c);
      if(tz[r]>it && nunc+d>=best) continue;
      if(d<bd){bd=d;bk=0;bx=r;nb=1;} else if(d==bd){ nb++; if(rnd()%nb==0){bk=0;bx=r;} } }
    int nsamp = e<=24 ? e : 24;
    for(int ss=0;ss<nsamp;ss++){ int w = (e<=24) ? ss : (int)(rnd()%e);
      int oi=W[w][i],oj=W[w][j],oc=W[w][k]; int before=nunc;
      sw(w,i,a); sw(w,j,b); sw(w,k,c); int d=nunc-before; sw(w,k,oc); sw(w,j,oj); sw(w,i,oi);
      if(tw[w]>it && nunc+d>=best) continue;
      if(d<bd){bd=d;bk=1;bx=w;nb=1;} else if(d==bd){ nb++; if(rnd()%nb==0){bk=1;bx=w;} } }
    if(bk<0 || rnd()%1000<10){ /* noise */
      if(e>0 && rnd()%2){ bk=1; bx=rnd()%e; } else if(nrowsof[L]>0){ bk=0; bx=rowsof[L][rnd()%nrowsof[L]]; } else { bk=1; bx=rnd()%(e>0?e:1); if(e==0) continue; } }
    if(bk==0){ sz(bx,c); tz[bx]=it+3+rnd()%8; }
    else { sw(bx,i,a); sw(bx,j,b); sw(bx,k,c); tw[bx]=it+2+rnd()%4; }
    if(nunc<best){ best=nunc; memcpy(zb,z,N); for(int w=0;w<e;w++) memcpy(Wb[w],W[w],k+1); }
    else if(nunc > 2*best+20){ memcpy(z,zb,N); for(int w=0;w<e;w++) memcpy(W[w],Wb[w],k+1); rebuild_counts(); }
  }
  done:
  printf("END best e=%d (N=%d) for k=%d; at stop e=%d uncovered=%d it=%ld %.0fs\n",beste,beste>=0?N+beste:-1,k+1,e,nunc,it,difftime(time(0),T0));
  return beste>=0?0:1;
}
