/* Local search repair for strength-3 covering arrays CA(N;3,k,v).
   State: N x k array.  cnt[triple][tuple] = number of rows showing tuple on triple.  Cost = #uncovered.
   Step: pick a random uncovered (triple T, tuple u); for every row r consider the move "write u into row r on T"
   (1-3 cell changes); take the best by delta (tabu on rows recently written to that triple, plus noise).
   Initial array: read from file (first N rows used; if the file has more columns than k they are cut, fewer columns
   or rows are filled at random).  usage: cals in.txt N k v seconds seed out.txt */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXK 64
#define MAXN 2048
static int N,k,v,v3;
static unsigned char A[MAXN][MAXK];
static int tid[MAXK][MAXK][MAXK], TI[MAXK*MAXK*MAXK/6+8][3], ntr;
static unsigned short *cnt; static int *pos,*unc,nunc;
static unsigned long long rs;
static inline unsigned long long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline void addu(int id){ if(pos[id]<0){ pos[id]=nunc; unc[nunc++]=id; } }
static inline void delu(int id){ int p=pos[id]; if(p>=0){ int l=unc[--nunc]; unc[p]=l; pos[l]=p; pos[id]=-1; } }
static inline int tup(int r,int i,int j,int l){ return (A[r][i]*v+A[r][j])*v+A[r][l]; }
static void setcell(int r,int c,int s){ /* apply with count maintenance */
  int old=A[r][c]; if(old==s) return;
  for(int a=0;a<k;a++){ if(a==c) continue; for(int b=a+1;b<k;b++){ if(b==c) continue;
      int x=c,y=a,z=b,t; if(x>y){t=x;x=y;y=t;} if(y>z){t=y;y=z;z=t;} if(x>y){t=x;x=y;y=t;}
      int tr=tid[x][y][z];
      int u1=tup(r,x,y,z); int id1=tr*v3+u1; if(--cnt[id1]==0) addu(id1);
      A[r][c]=s; int u2=tup(r,x,y,z); int id2=tr*v3+u2; if(cnt[id2]++==0) delu(id2); A[r][c]=old; } }
  A[r][c]=s;
}
static int deltacell(int r,int c,int s){
  int old=A[r][c]; if(old==s) return 0; int d=0;
  for(int a=0;a<k;a++){ if(a==c) continue; for(int b=a+1;b<k;b++){ if(b==c) continue;
      int x=c,y=a,z=b,t; if(x>y){t=x;x=y;y=t;} if(y>z){t=y;y=z;z=t;} if(x>y){t=x;x=y;y=t;}
      int tr=tid[x][y][z];
      int id1=tr*v3+tup(r,x,y,z); A[r][c]=s; int id2=tr*v3+tup(r,x,y,z); A[r][c]=old;
      if(cnt[id1]==1) d++; if(cnt[id2]==0) d--; } }
  return d;
}
int main(int argc,char**argv){
  if(argc<8){ fprintf(stderr,"usage: cals in.txt N k v seconds seed out.txt\n"); return 2; }
  N=atoi(argv[2]); k=atoi(argv[3]); v=atoi(argv[4]); double secs=atof(argv[5]); rs=strtoull(argv[6],0,10)*0x9E3779B97F4A7C15ULL+7; char*out=argv[7];
  v3=v*v*v; if(N>MAXN||k>MAXK){ fprintf(stderr,"too big\n"); return 2; }
  for(int r=0;r<N;r++) for(int c=0;c<k;c++) A[r][c]=rnd()%v;
  FILE*f=fopen(argv[1],"r"); int rr=0;
  if(f){ char line[65536]; while(fgets(line,sizeof line,f) && rr<N){ if(line[0]=='#'||line[0]=='\n') continue;
      char*p=line; int c=0; while(*p && c<MAXK){ while(*p==' '||*p=='\t') p++; if(*p<'0'||*p>'9') break; int x=strtol(p,&p,10); if(c<k) A[rr][c]=x%v; c++; } rr++; } fclose(f); }
  ntr=0; for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){ tid[i][j][l]=ntr; TI[ntr][0]=i;TI[ntr][1]=j;TI[ntr][2]=l; ntr++; }
  long nid=(long)ntr*v3; cnt=calloc(nid,sizeof(unsigned short)); pos=malloc(sizeof(int)*nid); unc=malloc(sizeof(int)*nid);
  for(long i=0;i<nid;i++) pos[i]=-1; nunc=0;
  for(int t=0;t<ntr;t++) for(int r=0;r<N;r++) cnt[(long)t*v3+tup(r,TI[t][0],TI[t][1],TI[t][2])]++;
  for(long i=0;i<nid;i++) if(cnt[i]==0) addu(i);
  printf("start: read %d rows, N=%d k=%d v=%d, uncovered=%d\n",rr,N,k,v,nunc); fflush(stdout);
  static long tabu[MAXN]; long it=0; int best=nunc; time_t T0=time(0); int tenure=N/10+2;
  while(nunc>0){
    it++;
    if((it&255)==0 && difftime(time(0),T0)>secs) break;
    int id=unc[rnd()%nunc]; int tr=id/v3, u=id%v3; int i=TI[tr][0],j=TI[tr][1],l=TI[tr][2];
    int ui=u/(v*v), uj=(u/v)%v, ul=u%v;
    int bd=1<<30, br=-1, nb=0;
    for(int r=0;r<N;r++){
      /* delta of writing (ui,uj,ul) into row r: apply sequentially, measure, revert */
      int oi=A[r][i],oj=A[r][j],ol=A[r][l];
      int d=0;
      d+=deltacell(r,i,ui); setcell(r,i,ui);
      d+=deltacell(r,j,uj); setcell(r,j,uj);
      d+=deltacell(r,l,ul);
      setcell(r,j,oj); setcell(r,i,oi);
      (void)ol;
      if(tabu[r]>it && nunc+d>=best) continue;
      if(d<bd){ bd=d; br=r; nb=1; } else if(d==bd){ nb++; if(rnd()%nb==0) br=r; }
    }
    if(br<0 || rnd()%1000<15) br=rnd()%N;
    setcell(br,i,ui); setcell(br,j,uj); setcell(br,l,ul); tabu[br]=it+tenure+rnd()%(tenure+1);
    if(nunc<best){ best=nunc; }
  }
  printf("%s N=%d k=%d v=%d uncovered=%d best=%d it=%ld %.0fs\n", nunc==0?"FOUND":"NOTFOUND",N,k,v,nunc,best,it,difftime(time(0),T0));
  if(nunc==0){ FILE*g=fopen(out,"w"); fprintf(g,"# CA(%d;3,%d,%d) by local search repair (cals)\n",N,k,v);
    for(int r=0;r<N;r++){ for(int c=0;c<k;c++) fprintf(g,"%s%d",c?" ":"",A[r][c]); fprintf(g,"\n"); } fclose(g); }
  return nunc==0?0:1;
}
