// repair: point-level tabu search (no symmetry) for an n-set with at most r points on every line.
// usage: repair inc.txt r start.idx|- target secs seed soldir tag
// Starts from start.idx (point indices) or empty, grows/shrinks to target size, then swaps points to remove
// overloaded lines.  On success writes soldir/q<q>_r<r>_n<n>_<tag>.idx and tries target+1.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 400
#define MAXQ1 20
static int q, N, R;
static int pon[MAXN][MAXQ1], lth[MAXN][MAXQ1];
static int nlth[MAXN];
static short join[MAXN][MAXN];
static int inS[MAXN], cnt[MAXN], rem_[MAXN], add_[MAXN];
static int S[MAXN], posS[MAXN], nS;
static long V;
static unsigned long long rs=0x2545F4914F6CDD1DULL;
static inline unsigned long long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+1e-9*t.tv_nsec; }

static void recompute(void){
    V=0;
    for(int L=0;L<N;L++){ cnt[L]=0; for(int t=0;t<=q;t++) cnt[L]+=inS[pon[L][t]]; if(cnt[L]>R) V+=cnt[L]-R; }
    for(int p=0;p<N;p++){ rem_[p]=0; add_[p]=0; for(int t=0;t<=q;t++){ int L=lth[p][t]; if(cnt[L]>R) rem_[p]++; if(cnt[L]>=R) add_[p]++; } }
}
// update line L count by d (+1/-1) and the rem/add of its points
static void bump(int L, int d){
    int c=cnt[L], c2=c+d;
    int ov1=c>R, ov2=c2>R, ge1=c>=R, ge2=c2>=R;
    if(c>R) V-=c-R;
    if(c2>R) V+=c2-R;
    cnt[L]=c2;
    if(ov1!=ov2 || ge1!=ge2){
        for(int t=0;t<=q;t++){ int p=pon[L][t]; rem_[p]+=ov2-ov1; add_[p]+=ge2-ge1; }
    }
}
static void addp(int p){ inS[p]=1; posS[p]=nS; S[nS++]=p; for(int t=0;t<=q;t++) bump(lth[p][t],+1); }
static void remp(int p){ inS[p]=0; int i=posS[p]; S[i]=S[--nS]; posS[S[i]]=i; for(int t=0;t<=q;t++) bump(lth[p][t],-1); }

static void save(const char *soldir, const char *tag){
    char fn[512]; snprintf(fn,sizeof fn,"%s/q%d_r%d_n%d_%s.idx",soldir,q,R,nS,tag);
    FILE *g=fopen(fn,"w"); if(!g) return;
    for(int i=0;i<nS;i++) fprintf(g,"%d\n",S[i]);
    fclose(g);
}

int main(int argc,char**argv){
    if(argc<9){ fprintf(stderr,"usage: repair inc.txt r start.idx|- target secs seed soldir tag\n"); return 1; }
    FILE *f=fopen(argv[1],"r"); if(!f){perror(argv[1]);return 1;}
    fscanf(f,"%d %d",&q,&N);
    for(int L=0;L<N;L++) for(int t=0;t<=q;t++) fscanf(f,"%d",&pon[L][t]);
    fclose(f);
    for(int L=0;L<N;L++) for(int t=0;t<=q;t++){ int p=pon[L][t]; lth[p][nlth[p]++]=L; }
    for(int L=0;L<N;L++) for(int a=0;a<=q;a++) for(int b=0;b<=q;b++) join[pon[L][a]][pon[L][b]]=L;
    R=atoi(argv[2]); int target=atoi(argv[4]); double secs=atof(argv[5]); rs ^= (unsigned long long)atoll(argv[6])*0x9E3779B97F4A7C15ULL;
    const char *soldir=argv[7], *tag=argv[8];
    recompute();
    if(strcmp(argv[3],"-")){
        FILE *g=fopen(argv[3],"r"); int p;
        while(g && fscanf(g,"%d",&p)==1) if(!inS[p]) addp(p);
        if(g) fclose(g);
    }
    double t0=now();
    static long tabuIn[MAXN], tabuOut[MAXN];
    long it=0; long bestV=1L<<40; int bestN=0;
    int n=target;
    while(nS>n){ // remove worst
        int bp=-1,bv=-1; for(int i=0;i<nS;i++){ int p=S[i]; if(rem_[p]>bv){bv=rem_[p];bp=p;} } remp(bp); }
    while(1){
        while(nS<n){ int bp=-1,bv=1<<30,nb=0; for(int p=0;p<N;p++) if(!inS[p]){ int v=add_[p]; if(v<bv){bv=v;bp=p;nb=1;} else if(v==bv){nb++; if(rnd()%nb==0) bp=p;} } addp(bp); }
        if(V==0){
            save(soldir,tag);
            printf("FOUND q=%d r=%d n=%d it=%ld secs=%.1f\n",q,R,nS,it,now()-t0); fflush(stdout);
            if(nS>bestN) bestN=nS;
            n++; bestV=1L<<40; continue;
        }
        if(now()-t0>secs) break;
        long lastImp=it;
        while(V>0){
            it++;
            if((it&1023)==0 && now()-t0>secs) break;
            // candidate removals: points on overloaded lines
            int bp=-1,bq=-1,nb=0; long bd=1L<<40;
            for(int i=0;i<nS;i++){
                int p=S[i]; if(rem_[p]==0) continue;
                for(int x=0;x<N;x++){
                    if(inS[x]) continue;
                    long d = -rem_[p] + add_[x] - (cnt[join[p][x]]==R);
                    int tabu = (tabuOut[p]>it) || (tabuIn[x]>it);
                    if(tabu && V+d>0) continue;
                    if(d<bd){bd=d;bp=p;bq=x;nb=1;}
                    else if(d==bd){ nb++; if(rnd()%nb==0){bp=p;bq=x;} }
                }
            }
            if(bp<0) { continue; }
            remp(bp); addp(bq);
            tabuIn[bp]=it+5+rnd()%10; tabuOut[bq]=it+3+rnd()%5;
            if(V<bestV){ bestV=V; lastImp=it; }
            if(it-lastImp>20000){ // kick
                for(int kk=0;kk<3;kk++){ int a=S[rnd()%nS]; int b; do{ b=rnd()%N; }while(inS[b]); remp(a); addp(b); }
                lastImp=it; bestV=V;
            }
        }
        if(V>0) break;
    }
    printf("END q=%d r=%d bestN=%d lastTarget=%d bestV=%ld it=%ld secs=%.1f\n",q,R,bestN,n,bestV,it,now()-t0);
    return 0;
}
