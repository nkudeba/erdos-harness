/* Krasikov-Lagarias LP^{NT}_k(lambda) (Acta Arith. 109 (2003), eqs. (2.8)-(2.14)), solved as a
 * nonlinear Perron-Frobenius problem: feasible iff there is c > 0 with c <= F_lambda(c), where
 *   F(c)[m] = lambda^-2 c[4m] + w_m * min(c[r_m], c[r_m+3^(k-1)], c[r_m+2*3^(k-1)])
 *   m = 2 mod 9: r_m = (4m-2)/3 mod 3^(k-1), w_m = lambda^(alpha-2)
 *   m = 5 mod 9: w_m = 0
 *   m = 8 mod 9: r_m = (2m-1)/3 mod 3^(k-1), w_m = lambda^(alpha-1)
 * Classes m = 2 mod 3 are indexed i = (m-2)/3, 0 <= i < 3^(k-1).
 * Power iteration (with averaging) gives r(F); bisection on lambda.
 * Usage: klsolve k lo hi tol outfile   -> prints lambda bracket, writes c at the best feasible lambda (doubles).
 * Floating point only: every claim is re-checked exactly by klcheck.py.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static int K; static uint64_t P3[40];
static uint32_t *S, *J; static uint8_t *T; static uint64_t N, NA;
static double *C, *FC, *AUX;

static void build(void){
  P3[0]=1; for(int i=1;i<40;i++) P3[i]=P3[i-1]*3;
  uint64_t M=P3[K]; N=P3[K-1]; NA=P3[K-2];
  S=malloc(N*4); J=malloc(N*4); T=malloc(N);
  for(uint64_t i=0;i<N;i++){
    uint64_t m=3*i+2; uint64_t m4=(4*m)%M; S[i]=(uint32_t)((m4-2)/3);
    uint64_t r9=m%9;
    if(r9==2){ uint64_t r=((4*m-2)/3)%P3[K-1]; T[i]=1; J[i]=(uint32_t)((r-2)/3); }
    else if(r9==5){ T[i]=2; J[i]=0; }
    else { uint64_t r=((2*m-1)/3)%P3[K-1]; T[i]=3; J[i]=(uint32_t)((r-2)/3); }
  }
}
/* lifts of auxiliary index j (class r = 3j+2 mod 3^(k-1)) are r, r+3^(k-1), r+2*3^(k-1): indices j, j+NA, j+2NA */
static void applyF(double l2, double w1, double w3, double *rmin, double *rmax){
  for(uint64_t j=0;j<NA;j++){ double a=C[j], b=C[j+NA], c=C[j+2*NA]; double mn=a<b?a:b; AUX[j]=mn<c?mn:c; }
  double lo=1e300, hi=0;
  for(uint64_t i=0;i<N;i++){
    double v=l2*C[S[i]];
    if(T[i]==1) v+=w1*AUX[J[i]]; else if(T[i]==3) v+=w3*AUX[J[i]];
    FC[i]=v; double q=v/C[i]; if(q<lo)lo=q; if(q>hi)hi=q;
  }
  *rmin=lo; *rmax=hi;
}
static const double ALPHA=1.5849625007211561814537389439478165087598144076924810604557526545410982277943585625222804749180882420909806624750592;

/* returns +1 feasible (rmin>1), -1 infeasible (rmax<1), 0 undecided; updates C */
static int test(double lam, int maxit, double *rmin_out, double *rmax_out){
  double l2=pow(lam,-2.0), w1=pow(lam,ALPHA-2.0), w3=pow(lam,ALPHA-1.0);
  double rmin=0,rmax=0;
  for(int it=0; it<maxit; it++){
    applyF(l2,w1,w3,&rmin,&rmax);
    if(rmin>1.0+1e-13){ *rmin_out=rmin; *rmax_out=rmax; return 1; }
    if(rmax<1.0-1e-13){ *rmin_out=rmin; *rmax_out=rmax; return -1; }
    /* averaged power step: c <- (c + F(c)/rho)/2, rho = geometric mean estimate */
    double rho=sqrt(rmin*rmax), mx=0;
    for(uint64_t i=0;i<N;i++){ C[i]=0.5*(C[i]+FC[i]/rho); if(C[i]>mx) mx=C[i]; }
    for(uint64_t i=0;i<N;i++) C[i]/=mx;
  }
  *rmin_out=rmin; *rmax_out=rmax; return 0;
}

int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage: klsolve k lo hi tol outfile [maxit]\n");return 2;}
  K=atoi(argv[1]); double lo=atof(argv[2]), hi=atof(argv[3]), tol=atof(argv[4]); const char*out=argv[5];
  int maxit = argc>6? atoi(argv[6]) : 200000;
  build(); C=malloc(N*8); FC=malloc(N*8); AUX=malloc(NA*8);
  for(uint64_t i=0;i<N;i++) C[i]=1.0;
  if(tol<=0){ /* single-lambda mode: find c with F(c) >= (1+margin) c at lambda=lo (feasible) or F(c) <= (1-margin) c at lambda=hi (infeasible) */
    double margin=-tol; double lam = lo; int want=+1; if(hi<lo){ lam=lo; } 
    if(strcmp(out+strlen(out)-4,".inf")==0) want=-1;
    double l2=pow(lam,-2.0), w1=pow(lam,ALPHA-2.0), w3=pow(lam,ALPHA-1.0), rmin=0,rmax=0;
    for(int it=0; it<maxit; it++){
      applyF(l2,w1,w3,&rmin,&rmax);
      if(want==1 && rmin>1.0+margin) break;
      if(want==-1 && rmax<1.0-margin) break;
      double rho=sqrt(rmin*rmax), mx=0;
      for(uint64_t i=0;i<N;i++){ C[i]=0.5*(C[i]+FC[i]/rho); if(C[i]>mx) mx=C[i]; }
      for(uint64_t i=0;i<N;i++) C[i]/=mx;
    }
    printf("k=%d lam=%.12f want=%d rmin-1=%.3e rmax-1=%.3e\n",K,lam,want,rmin-1,rmax-1);
    if((want==1 && rmin>1.0+margin) || (want==-1 && rmax<1.0-margin)){
      FILE*f=fopen(out,"wb"); fwrite(&lam,8,1,f); fwrite(C,8,N,f); fclose(f); return 0; }
    return 1;
  }
  double *best=malloc(N*8); int have=0; double bestlam=0;
  double rmin,rmax; int r;
  /* make sure lo is feasible */
  r=test(lo,maxit,&rmin,&rmax);
  if(r!=1){ fprintf(stderr,"lo=%.10f not certified feasible (r=%d rmin=%.15f rmax=%.15f)\n",lo,r,rmin,rmax); return 1; }
  memcpy(best,C,N*8); have=1; bestlam=lo;
  while(hi-lo>tol){
    double mid=0.5*(lo+hi);
    r=test(mid,maxit,&rmin,&rmax);
    fprintf(stderr,"k=%d lam=%.12f -> %d (rmin=%.15f rmax=%.15f)\n",K,mid,r,rmin,rmax);
    if(r==1){ lo=mid; memcpy(best,C,N*8); bestlam=mid; }
    else if(r==-1){ hi=mid; }
    else { /* undecided: use mean ratio */ if(sqrt(rmin*rmax)>=1.0) lo=mid; else hi=mid; memcpy(C,best,N*8); }
  }
  printf("k=%d lambda_feasible=%.12f lambda_hi=%.12f gamma=%.10f\n",K,bestlam,hi,log2(bestlam));
  FILE*f=fopen(out,"wb"); fwrite(&bestlam,8,1,f); fwrite(best,8,N,f); fclose(f);
  return 0;
}
