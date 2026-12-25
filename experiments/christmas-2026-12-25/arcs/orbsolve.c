// orbsolve: unions of point orbits with at most r points on every line.
// usage: orbsolve prob.txt "r:table,r:table,..." secs_per_r seed soldir [exact_max_orbits] [nodelimit]
// For each r: tabu search for secs/3 (lower bound), then exact branch and bound if #orbits <= exact_max_orbits,
// else tabu for the rest.  Prints: RES <prob> r=<r> best=<n> table=<t> exact=<0|1> secs=<s> orbits=<m> order=<o>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>

#define MAXM 400
#define MAXK 400
static int q, N, order, m, k;
static char label[256];
static int osz[MAXM], lsz[MAXK];
static int *opts[MAXM];
static int A[MAXK][MAXM];
static int colnz[MAXM][MAXK], ncolnz[MAXM];
static int R;
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+1e-9*t.tv_nsec; }
static unsigned long long rs = 88172645463325252ULL;
static inline unsigned long long rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }

static int best; static int bestx[MAXM];

// ---------------- tabu ----------------
static void tabu(double secs){
    static int x[MAXM], cnt[MAXK], tl[MAXM];
    double t0 = now();
    memset(x,0,sizeof x); memset(cnt,0,sizeof cnt); memset(tl,0,sizeof tl);
    int W = 0; long V = 0;
    double lam = 1.0; int feasCount = 0;
    long it = 0;
    // greedy start
    for(int j=0;j<m;j++){
        int ok=1; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; if(cnt[L]+A[L][j]>R){ok=0;break;}}
        if(ok){ x[j]=1; W+=osz[j]; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; cnt[L]+=A[L][j];} }
    }
    if(W>best){ best=W; memcpy(bestx,x,sizeof(int)*m); }
    int stall=0;
    while(1){
        it++;
        if((it&255)==0){ if(now()-t0>secs) break; }
        int bj=-1; double bd=-1e18; int nb=0;
        for(int j=0;j<m;j++){
            int s = x[j]? -1: 1;
            long dV=0;
            for(int t=0;t<ncolnz[j];t++){
                int L=colnz[j][t]; int c=cnt[L], c2=c+s*A[L][j];
                int e1 = c>R? c-R:0, e2 = c2>R? c2-R:0;
                dV += (long)lsz[L]*(e2-e1);
            }
            int dW = s*osz[j];
            double d = dW - lam*dV;
            int asp = (V+dV==0 && W+dW>best);
            if(tl[j]>it && !asp) continue;
            if(asp) d += 1e9;
            if(d>bd){ bd=d; bj=j; nb=1; }
            else if(d==bd){ nb++; if(rnd()%nb==0) bj=j; }
        }
        if(bj<0){ continue; }
        int j=bj, s = x[j]? -1: 1;
        for(int t=0;t<ncolnz[j];t++){
            int L=colnz[j][t]; int c=cnt[L], c2=c+s*A[L][j];
            int e1 = c>R? c-R:0, e2 = c2>R? c2-R:0;
            V += (long)lsz[L]*(e2-e1); cnt[L]=c2;
        }
        W += s*osz[j]; x[j]^=1;
        tl[j] = it + 3 + (int)(rnd()% (unsigned)(m/8+2));
        if(V==0){ feasCount++; if(W>best){ best=W; memcpy(bestx,x,sizeof(int)*m); stall=0; } }
        stall++;
        if((it%100)==0){ if(feasCount>50) lam*=0.92; else lam*=1.08; if(lam<0.05)lam=0.05; if(lam>50)lam=50; feasCount=0; }
        if(stall>20000+50*m){ // perturb
            stall=0;
            for(int r2=0;r2<1+m/10;r2++){ int jj=rnd()%m; int s2=x[jj]?-1:1;
                for(int t=0;t<ncolnz[jj];t++){int L=colnz[jj][t]; int c=cnt[L],c2=c+s2*A[L][jj]; int e1=c>R?c-R:0,e2=c2>R?c2-R:0; V+=(long)lsz[L]*(e2-e1); cnt[L]=c2;}
                W+=s2*osz[jj]; x[jj]^=1; }
        }
    }
}

// ---------------- exact branch and bound ----------------
static long nodes, nodelimit; static int aborted;
static int ecnt[MAXK];
static int ex[MAXM];
static int ord_by_ratio[MAXK][MAXM]; // per line orbit, orbits sorted by osz/A desc (A>0 only), count in nratio
static int nratio[MAXK];
static double ratio_tmp[MAXM];
static int cmp_ratio(const void*a,const void*b){ double x=ratio_tmp[*(int*)a], y=ratio_tmp[*(int*)b]; return x<y?1:x>y?-1:0; }
static int inP[MAXM];
static double uL[MAXK], rc[MAXM], Ubase, Sused;
static void lagr_root(void){
    // subgradient optimisation of the Lagrangian dual of the LP relaxation (x in [0,1])
    double u[MAXK], bu[MAXK]; double bestL=1e18;
    for(int L=0;L<k;L++) u[L]=0.0;
    // start: uniform multipliers
    double theta=2.0; int noimp=0;
    for(int it=0; it<3000; it++){
        double val=0, g[MAXK];
        for(int L=0;L<k;L++){ val+=u[L]*R; g[L]=R; }
        for(int j=0;j<m;j++){
            double c=osz[j]; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; c-=u[L]*A[L][j];}
            if(c>0){ val+=c; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; g[L]-=A[L][j];} }
        }
        if(val<bestL-1e-9){ bestL=val; memcpy(bu,u,sizeof(double)*k); noimp=0; } else if(++noimp>30){ theta*=0.5; noimp=0; }
        if(theta<1e-4) break;
        double nn=0; for(int L=0;L<k;L++){ double gl=g[L]; if(u[L]<=0 && gl>0) gl=0; nn+=gl*gl; }
        if(nn<1e-12) break;
        double tstep = theta*(val - (best+0.5))/nn; if(tstep<1e-6) tstep=1e-6;
        for(int L=0;L<k;L++){ u[L]-=tstep*g[L]; if(u[L]<0) u[L]=0; }
    }
    memcpy(uL,bu,sizeof(double)*k);
    Ubase=0; for(int L=0;L<k;L++) Ubase+=uL[L]*R;
    for(int j=0;j<m;j++){ double c=osz[j]; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; c-=uL[L]*A[L][j];} rc[j]=c; }
    Sused=0;
    fprintf(stderr,"lagrangian root bound %.3f (best %d)\n",bestL,best);
}

static void dfs(int *P, int np, int W){
    if(aborted) return;
    if(++nodes > nodelimit){ aborted=1; return; }
    if(W>best){ best=W; memcpy(bestx,ex,sizeof(int)*m); }
    if(np==0) return;
    int sum=0; for(int i=0;i<np;i++) sum+=osz[P[i]];
    if(W+sum<=best) return;
    { double lb = W + Ubase - Sused; for(int i=0;i<np;i++) if(rc[P[i]]>0) lb+=rc[P[i]];
      if(lb < best+1-1e-6) return; }
    // knapsack bound per line orbit (fractional)
    if(np>3){
        for(int i=0;i<np;i++) inP[P[i]]=1;
        int bound = W+sum;
        for(int L=0;L<k && bound>best;L++){
            int cap = R-ecnt[L];
            // weight of P members not on L is free
            int tot=0, use=0; double frac=0;
            int freew=sum;
            for(int t=0;t<nratio[L];t++){ int j=ord_by_ratio[L][t]; if(inP[j]) freew-=osz[j]; }
            tot=freew; int c=cap;
            for(int t=0;t<nratio[L];t++){ int j=ord_by_ratio[L][t]; if(!inP[j]) continue;
                if(A[L][j]<=c){ c-=A[L][j]; tot+=osz[j]; }
                else { frac = (double)osz[j]*c/A[L][j]; c=0; break; } }
            (void)use;
            int b = W + tot + (int)floor(frac+1e-9);
            if(b<bound) bound=b;
        }
        for(int i=0;i<np;i++) inP[P[i]]=0;
        if(bound<=best) return;
    }
    int v=P[0];
    // include v
    {
        for(int t=0;t<ncolnz[v];t++){int L=colnz[v][t]; ecnt[L]+=A[L][v];}
        int *P2 = (int*)alloca(sizeof(int)*np); int n2=0;
        for(int i=1;i<np;i++){ int u=P[i]; int ok=1;
            for(int t=0;t<ncolnz[u];t++){int L=colnz[u][t]; if(ecnt[L]+A[L][u]>R){ok=0;break;}}
            if(ok) P2[n2++]=u; }
        ex[v]=1; Sused += osz[v]-rc[v];
        dfs(P2,n2,W+osz[v]);
        ex[v]=0; Sused -= osz[v]-rc[v];
        for(int t=0;t<ncolnz[v];t++){int L=colnz[v][t]; ecnt[L]-=A[L][v];}
    }
    dfs(P+1,np-1,W);
}

static int exact(void){
    memset(ecnt,0,sizeof ecnt); memset(ex,0,sizeof ex); nodes=0; aborted=0;
    for(int L=0;L<k;L++){ nratio[L]=0; for(int j=0;j<m;j++) if(A[L][j]>0){ ord_by_ratio[L][nratio[L]++]=j; ratio_tmp[j]=(double)osz[j]/A[L][j]; }
        qsort(ord_by_ratio[L],nratio[L],sizeof(int),cmp_ratio); }
    lagr_root();
    int P[MAXM], np=0;
    for(int j=0;j<m;j++){ int ok=1; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; if(A[L][j]>R){ok=0;break;}} if(ok) P[np++]=j; }
    dfs(P,np,0);
    return !aborted;
}

int main(int argc, char **argv){
    if(argc<6){ fprintf(stderr,"usage\n"); return 1; }
    const char *pf=argv[1]; char *rlist=strdup(argv[2]); double secs=atof(argv[3]); rs ^= (unsigned long long)atoll(argv[4])*0x9E3779B97F4A7C15ULL;
    const char *soldir=argv[5]; int exmax = argc>6? atoi(argv[6]): 60; nodelimit = argc>7? atol(argv[7]): 200000000L;
    FILE *f=fopen(pf,"r"); if(!f){perror(pf);return 1;}
    char line[1<<16];
    fgets(line,sizeof line,f); sscanf(line,"%d %d %d %255s",&q,&N,&order,label);
    fgets(line,sizeof line,f); // gens comment
    if(fscanf(f,"%d",&m)!=1) return 1;
    for(int j=0;j<m;j++) fscanf(f,"%d",&osz[j]);
    for(int j=0;j<m;j++){ opts[j]=malloc(sizeof(int)*osz[j]); for(int t=0;t<osz[j];t++) fscanf(f,"%d",&opts[j][t]); }
    fscanf(f,"%d",&k);
    for(int L=0;L<k;L++) fscanf(f,"%d",&lsz[L]);
    for(int L=0;L<k;L++) for(int j=0;j<m;j++) fscanf(f,"%d",&A[L][j]);
    fclose(f);
    for(int j=0;j<m;j++){ ncolnz[j]=0; for(int L=0;L<k;L++) if(A[L][j]) colnz[j][ncolnz[j]++]=L; }
    const char *base = strrchr(pf,'/'); base = base? base+1: pf;
    char *tok = strtok(rlist,",");
    while(tok){
        int r, tab; if(sscanf(tok,"%d:%d",&r,&tab)!=2){ tok=strtok(NULL,","); continue; }
        R=r; best=0; memset(bestx,0,sizeof bestx);
        double t0=now();
        int isexact=0;
        if(m<=exmax){
            tabu(secs*0.2);
            isexact = exact();
        } else {
            tabu(secs);
        }
        double el=now()-t0;
        printf("RES %s r=%d best=%d table=%d exact=%d secs=%.1f orbits=%d order=%d label=%s nodes=%ld\n",base,r,best,tab,isexact,el,m,order,label,nodes);
        fflush(stdout);
        if(best>=tab-3 && soldir[0]!='-'){
            char fn[512]; snprintf(fn,sizeof fn,"%s/q%d_r%d_n%d_%s.idx",soldir,q,r,best,base);
            FILE *g=fopen(fn,"w");
            if(g){ for(int j=0;j<m;j++) if(bestx[j]) for(int t=0;t<osz[j];t++) fprintf(g,"%d\n",opts[j][t]); fclose(g); }
        }
        nodes=0;
        tok=strtok(NULL,",");
    }
    return 0;
}
