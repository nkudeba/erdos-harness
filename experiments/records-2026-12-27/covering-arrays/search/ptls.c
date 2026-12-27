/* Focused local search for a partition-type starter: an m x k array over v symbols in which every 3 columns
   (i<j<l) show in some row each of the 4 types: 0 all distinct, 1 i=j!=l, 2 i=l!=j, 3 j=l!=i.
   Developed under the sharply 3-transitive group S_v (v=3,4) plus v constant rows -> CA(m*v!/(v-3)!... + v;3,k,v).
   usage: ptls m k v seconds seed out.json */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXK 72
#define MAXM 40
static int m, k, v;
static int A[MAXM][MAXK];
static int tid[MAXK][MAXK][MAXK];
static int ntr;
static int *cnt;           /* cnt[tr*4+T] */
static int *pos;           /* position in uncovered list or -1 */
static int *unc, nunc;
static int TI[MAXK*MAXK*MAXK/6+10][3];
static long tabu[MAXM][MAXK];
static unsigned long long rs;
static inline unsigned long long rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static inline int typ(int x,int y,int z){ if(x==y){ if(y==z) return 4; return 1;} if(x==z) return 2; if(y==z) return 3; return 0; }
static inline void addunc(int id){ if(pos[id]<0){ pos[id]=nunc; unc[nunc++]=id; } }
static inline void delunc(int id){ int p=pos[id]; if(p>=0){ int last=unc[--nunc]; unc[p]=last; pos[last]=p; pos[id]=-1; } }
static void sort3(int a,int b,int c,int*o){ int t; if(a>b){t=a;a=b;b=t;} if(b>c){t=b;b=c;c=t;} if(a>b){t=a;a=b;b=t;} o[0]=a;o[1]=b;o[2]=c; }
static void rebuild(void){
  memset(cnt,0,sizeof(int)*ntr*4); nunc=0;
  for(int t=0;t<ntr;t++){ int i=TI[t][0],j=TI[t][1],l=TI[t][2];
    for(int r=0;r<m;r++){ int T=typ(A[r][i],A[r][j],A[r][l]); if(T<4) cnt[t*4+T]++; } }
  for(int id=0;id<ntr*4;id++){ pos[id]=-1; }
  for(int id=0;id<ntr*4;id++) if(cnt[id]==0) addunc(id);
}
static int delta(int r,int c,int s){
  int old=A[r][c]; int d=0; int o[3];
  for(int j=0;j<k;j++){ if(j==c) continue; for(int l=j+1;l<k;l++){ if(l==c) continue;
      sort3(c,j,l,o); int t=tid[o[0]][o[1]][o[2]];
      int x[3]; for(int q=0;q<3;q++) x[q]=(o[q]==c)?old:A[r][o[q]];
      int t1=typ(x[0],x[1],x[2]);
      for(int q=0;q<3;q++) if(o[q]==c) x[q]=s;
      int t2=typ(x[0],x[1],x[2]);
      if(t1==t2) continue;
      if(t1<4 && cnt[t*4+t1]==1) d++;
      if(t2<4 && cnt[t*4+t2]==0) d--; } }
  return d;
}
static void apply(int r,int c,int s){
  int old=A[r][c]; int o[3];
  for(int j=0;j<k;j++){ if(j==c) continue; for(int l=j+1;l<k;l++){ if(l==c) continue;
      sort3(c,j,l,o); int t=tid[o[0]][o[1]][o[2]];
      int x[3]; for(int q=0;q<3;q++) x[q]=(o[q]==c)?old:A[r][o[q]];
      int t1=typ(x[0],x[1],x[2]);
      for(int q=0;q<3;q++) if(o[q]==c) x[q]=s;
      int t2=typ(x[0],x[1],x[2]);
      if(t1==t2) continue;
      if(t1<4){ if(--cnt[t*4+t1]==0) addunc(t*4+t1); }
      if(t2<4){ if(cnt[t*4+t2]++==0) delunc(t*4+t2); } } }
  A[r][c]=s;
}
int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage: ptls m k v seconds seed out.json\n"); return 2; }
  m=atoi(argv[1]); k=atoi(argv[2]); v=atoi(argv[3]); double secs=atof(argv[4]); rs=strtoull(argv[5],0,10)*2654435761ULL+1; char*out=argv[6];
  if(m>MAXM||k>MAXK||v<3){ fprintf(stderr,"bad params\n"); return 2; }
  ntr=0; for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){ tid[i][j][l]=ntr; TI[ntr][0]=i;TI[ntr][1]=j;TI[ntr][2]=l; ntr++; }
  cnt=malloc(sizeof(int)*ntr*4); pos=malloc(sizeof(int)*ntr*4); unc=malloc(sizeof(int)*ntr*4);
  for(int r=0;r<m;r++)for(int c=0;c<k;c++) A[r][c]=rnd()%v;
  rebuild();
  clock_t t0=clock(); long it=0; int best=nunc; long lastimp=0;
  int tenure = 2 + m*k/40;
  while(nunc>0){
    it++;
    if((it&1023)==0){ double el=(double)(clock()-t0)/CLOCKS_PER_SEC; if(el>secs) break; }
    int id=unc[rnd()%nunc]; int t=id/4, T=id%4; int i=TI[t][0],j=TI[t][1],l=TI[t][2];
    int bd=1<<30, br=-1, bc=-1, bs=-1, nb=0;
    int cols[3]={i,j,l};
    for(int r=0;r<m;r++) for(int q=0;q<3;q++){ int c=cols[q];
        for(int s=0;s<v;s++){ if(s==A[r][c]) continue;
          int x[3]={A[r][i],A[r][j],A[r][l]}; x[q]=s; if(typ(x[0],x[1],x[2])!=T) continue;
          int d=delta(r,c,s);
          int istabu = tabu[r][c] > it;
          if(istabu && nunc+d >= best) continue;
          if(d<bd){ bd=d; br=r; bc=c; bs=s; nb=1; } else if(d==bd){ nb++; if(rnd()%nb==0){ br=r; bc=c; bs=s; } } } }
    if(br<0 || (rnd()%100)<3){ /* noise: random candidate move for this item */
      int r=rnd()%m, q=rnd()%3, c=cols[q]; int s=rnd()%v; if(s==A[r][c]) s=(s+1)%v; br=r; bc=c; bs=s; }
    apply(br,bc,bs); tabu[br][bc]=it+tenure+(rnd()%5);
    if(nunc<best){ best=nunc; lastimp=it; }
    if(it-lastimp > 2000000){ /* restart-perturb */ for(int z=0;z<m*k/10+1;z++){ int r=rnd()%m,c=rnd()%k; apply(r,c,rnd()%v);} lastimp=it; best=nunc; }
  }
  double el=(double)(clock()-t0)/CLOCKS_PER_SEC;
  if(nunc==0){
    FILE*f=fopen(out,"w"); fprintf(f,"{\"m\": %d, \"k\": %d, \"v\": %d, \"starter\": [",m,k,v);
    for(int r=0;r<m;r++){ fprintf(f,"%s[",r?", ":""); for(int c=0;c<k;c++) fprintf(f,"%s%d",c?", ":"",A[r][c]); fprintf(f,"]"); }
    fprintf(f,"]}\n"); fclose(f);
    printf("FOUND m=%d k=%d v=%d it=%ld %.1fs\n",m,k,v,it,el);
  } else printf("NOTFOUND m=%d k=%d v=%d best=%d it=%ld %.1fs\n",m,k,v,best,it,el);
  return nunc==0?0:1;
}
