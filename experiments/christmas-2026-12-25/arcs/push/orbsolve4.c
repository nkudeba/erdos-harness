// orbsolve4 = the colleague's orbsolve3.c plus a collect pass: after an exact solve with optimum B >= table-slack,
// enumerate up to K maximal orbit unions of size >= B-slack (args 14, 15), each written as <soldir>/q_r_n<W>_<prob>_c<k>.idx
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
static const char *initfile=NULL; static int collect_k_arg=0, collect_slack_arg=0;

// ---------------- tabu ----------------
static void tabu(double secs){
    static int x[MAXM], cnt[MAXK], tl[MAXM];
    double t0 = now();
    memset(x,0,sizeof x); memset(cnt,0,sizeof cnt); memset(tl,0,sizeof tl);
    int W = 0; long V = 0;
    double lam = 1.0; int feasCount = 0;
    long it = 0;
    if(initfile){
        static char inS[100000]; memset(inS,0,sizeof inS);
        FILE *g=fopen(initfile,"r"); int p; while(g && fscanf(g,"%d",&p)==1) inS[p]=1; if(g) fclose(g);
        for(int j=0;j<m;j++){ int all=1; for(int t=0;t<osz[j];t++) if(!inS[opts[j][t]]){all=0;break;}
            if(all){ x[j]=1; W+=osz[j]; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; cnt[L]+=A[L][j];} } }
        for(int L=0;L<k;L++) if(cnt[L]>R) V+=(long)lsz[L]*(cnt[L]-R);
        fprintf(stderr,"init W=%d V=%ld\n",W,V);
    }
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
static int reopt_depth = 12, reopt_iters = 40;
// Lagrangian bound for the subproblem: candidates P, capacities R-ecnt[L]. u is optimised in place.
static double lagr_opt(const int *P, int np, double *u, int iters, double target){
    double bestL=1e18, bu[MAXK], g[MAXK]; double theta=1.0; int noimp=0;
    for(int it=0; it<=iters; it++){
        double val=0;
        for(int L=0;L<k;L++){ double cap=R-ecnt[L]; val+=u[L]*cap; g[L]=cap; }
        for(int i=0;i<np;i++){ int j=P[i];
            double c=osz[j]; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; c-=u[L]*A[L][j];}
            if(c>0){ val+=c; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; g[L]-=A[L][j];} }
        }
        if(val<bestL-1e-9){ bestL=val; memcpy(bu,u,sizeof(double)*k); noimp=0; } else if(++noimp>5){ theta*=0.5; noimp=0; }
        if(bestL < target-1e-6 || it==iters || theta<1e-3) break;
        double nn=0; for(int L=0;L<k;L++){ double gl=g[L]; if(u[L]<=0 && gl>0) gl=0; nn+=gl*gl; }
        if(nn<1e-12) break;
        double tstep = theta*(val - target + 0.5)/nn; if(tstep<1e-4) tstep=1e-4;
        for(int L=0;L<k;L++){ u[L]-=tstep*g[L]; if(u[L]<0) u[L]=0; }
    }
    memcpy(u,bu,sizeof(double)*k);
    return bestL;
}
static double lagr_eval(const int *P, int np, const double *u){
    double val=0;
    for(int L=0;L<k;L++) val+=u[L]*(R-ecnt[L]);
    for(int i=0;i<np;i++){ int j=P[i]; double c=osz[j]; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; c-=u[L]*A[L][j];} if(c>0) val+=c; }
    return val;
}

static int collectK = 0, collectThr = 0, ncollect = 0; static char collectBase[600];
static void collect_write(int W){
    char fn2[900]; snprintf(fn2, sizeof fn2, collectBase, W, ncollect);
    FILE *g = fopen(fn2, "w"); if (!g) return;
    for (int j = 0; j < m; j++) if (ex[j]) for (int t = 0; t < osz[j]; t++) fprintf(g, "%d\n", opts[j][t]);
    fclose(g); ncollect++;
}
static void dfs(int *P, int np, int W, int depth, const double *up){
    if(aborted) return;
    if(++nodes > nodelimit){ aborted=1; return; }
    if(collectK){ if(np==0 && W>=collectThr){ collect_write(W); if(ncollect>=collectK){ aborted=1; return; } } }
    else if(W>best){ best=W; memcpy(bestx,ex,sizeof(int)*m); }
    if(np==0) return;
    int sum=0; for(int i=0;i<np;i++) sum+=osz[P[i]];
    if(W+sum<=best) return;
    double *u = (double*)alloca(sizeof(double)*k);
    memcpy(u,up,sizeof(double)*k);
    {
        double target = best+1-W, lb;
        if(depth<=reopt_depth) lb = lagr_opt(P,np,u,reopt_iters,target);
        else lb = lagr_eval(P,np,u);
        if(lb < target-1e-6) return;
    }
    int v=P[0];
    {
        for(int t=0;t<ncolnz[v];t++){int L=colnz[v][t]; ecnt[L]+=A[L][v];}
        int *P2 = (int*)alloca(sizeof(int)*np); int n2=0;
        for(int i=1;i<np;i++){ int uu=P[i]; int ok=1;
            for(int t=0;t<ncolnz[uu];t++){int L=colnz[uu][t]; if(ecnt[L]+A[L][uu]>R){ok=0;break;}}
            if(ok) P2[n2++]=uu; }
        ex[v]=1;
        dfs(P2,n2,W+osz[v],depth+1,u);
        ex[v]=0;
        for(int t=0;t<ncolnz[v];t++){int L=colnz[v][t]; ecnt[L]-=A[L][v];}
    }
    dfs(P+1,np-1,W,depth+1,u);
}


// ---------------- large neighbourhood search with the exact solver on random sub-problems ----------------
static void lns(double secs, int fsz, long subnodes){
    double t0=now();
    int cur[MAXM]; memcpy(cur,bestx,sizeof(int)*m); int Wcur=best;
    int inF[MAXM]; long it=0; int lastPrint=Wcur;
    long savedlimit=nodelimit;
    while(now()-t0<secs){
        it++;
        memset(inF,0,sizeof(int)*m); int nf=0;
        if(rnd()&1){ int L=rnd()%k; for(int j=0;j<m && nf<fsz;j++) if(A[L][j]>0 && !inF[j]){inF[j]=1;nf++;} }
        while(nf<fsz && nf<m){ int j=rnd()%m; if(!inF[j]){inF[j]=1;nf++;} }
        memset(ecnt,0,sizeof(int)*k); int Wfix=0;
        for(int j=0;j<m;j++){ ex[j]=0; if(cur[j]&&!inF[j]){ ex[j]=1; Wfix+=osz[j]; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; ecnt[L]+=A[L][j];} } }
        int P[MAXM], np=0;
        for(int j=0;j<m;j++) if(inF[j]){ int ok=1; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; if(ecnt[L]+A[L][j]>R){ok=0;break;}} if(ok) P[np++]=j; }
        int sideways = (rnd()%3==0);
        best = sideways? Wcur-1: Wcur;
        memcpy(bestx,cur,sizeof(int)*m);
        nodes=0; aborted=0; nodelimit=subnodes;
        double u0[MAXK]; for(int L=0;L<k;L++) u0[L]=0;
        dfs(P,np,Wfix,0,u0);
        if(best>=Wcur && (best>Wcur || sideways)){
            if(memcmp(bestx,cur,sizeof(int)*m)){ memcpy(cur,bestx,sizeof(int)*m); Wcur=best; }
        }
        if(Wcur>lastPrint){ fprintf(stderr,"lns it=%ld W=%d t=%.1f\n",it,Wcur,now()-t0); lastPrint=Wcur; }
    }
    nodelimit=savedlimit;
    best=Wcur; memcpy(bestx,cur,sizeof(int)*m);
}

static int exact(void){
    memset(ecnt,0,sizeof ecnt); memset(ex,0,sizeof ex); nodes=0; aborted=0;
    for(int L=0;L<k;L++){ nratio[L]=0; for(int j=0;j<m;j++) if(A[L][j]>0){ ord_by_ratio[L][nratio[L]++]=j; ratio_tmp[j]=(double)osz[j]/A[L][j]; }
        qsort(ord_by_ratio[L],nratio[L],sizeof(int),cmp_ratio); }
    int P[MAXM], np=0;
    for(int j=0;j<m;j++){ int ok=1; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; if(A[L][j]>R){ok=0;break;}} if(ok) P[np++]=j; }
    double u0[MAXK]; for(int L=0;L<k;L++) u0[L]=0;
    double root = lagr_opt(P,np,u0,3000,best+1);
    fprintf(stderr,"root lagrangian bound %.3f best %d\n",root,best);
    dfs(P,np,0,0,u0);
    return !aborted;
}

int main(int argc, char **argv){
    if(argc<6){ fprintf(stderr,"usage\n"); return 1; }
    const char *pf=argv[1]; char *rlist=strdup(argv[2]); double secs=atof(argv[3]); rs ^= (unsigned long long)atoll(argv[4])*0x9E3779B97F4A7C15ULL;
    const char *soldir=argv[5]; int exmax = argc>6? atoi(argv[6]): 60; nodelimit = argc>7? atol(argv[7]): 200000000L; if(argc>8) reopt_depth=atoi(argv[8]); if(argc>9) reopt_iters=atoi(argv[9]); double lns_secs = argc>10? atof(argv[10]): 0; int lns_fsz = argc>11? atoi(argv[11]): 40; long lns_nodes = argc>12? atol(argv[12]): 200000; if(argc>13 && strcmp(argv[13],"-")) initfile=argv[13]; collect_k_arg = argc>14? atoi(argv[14]): 0; collect_slack_arg = argc>15? atoi(argv[15]): 0;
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
            if(lns_secs>0) lns(lns_secs, lns_fsz, lns_nodes);
        }
        double el=now()-t0;
        printf("RES %s r=%d best=%d table=%d exact=%d secs=%.1f orbits=%d order=%d label=%s nodes=%ld\n",base,r,best,tab,isexact,el,m,order,label,nodes);
        fflush(stdout);
        if(collect_k_arg>0 && isexact && best>=tab-collect_slack_arg && soldir[0]!='-'){
            int B=best; collectK=collect_k_arg; collectThr=B-collect_slack_arg; ncollect=0;
            snprintf(collectBase, sizeof collectBase, "%s/q%d_r%d_n%%d_%s_c%%d.idx", soldir, q, r, base);
            int sb=best; best=collectThr-1; memset(ecnt,0,sizeof ecnt); memset(ex,0,sizeof ex); nodes=0; aborted=0;
            int P[MAXM], np=0;
            for(int j=0;j<m;j++){ int ok=1; for(int t=0;t<ncolnz[j];t++){int L=colnz[j][t]; if(A[L][j]>R){ok=0;break;}} if(ok) P[np++]=j; }
            double u0[MAXK]; for(int L=0;L<k;L++) u0[L]=0;
            lagr_opt(P,np,u0,3000,collectThr);
            dfs(P,np,0,0,u0);
            printf("COLLECT %s r=%d best=%d thr=%d written=%d nodes=%ld complete=%d\n",base,r,B,collectThr,ncollect,nodes,!aborted); fflush(stdout);
            collectK=0; best=sb;
        }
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
