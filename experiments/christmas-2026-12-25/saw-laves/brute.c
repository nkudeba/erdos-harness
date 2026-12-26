/* brute.c: count n-step self-avoiding walks from every vertex class of a lattice table by plain depth-first search.
   usage: brute table nmax        output: class degree c_1 c_2 ... */
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
#include <string.h>
static int nc,deg[16],nb[16][16][3],N; static unsigned long long cnt[16][64];
#define S 160
static void go(char*occ,int c,int x,int y,int n,unsigned long long*k){
  for(int i=0;i<deg[c];i++){ int d=nb[c][i][0],X=x+nb[c][i][1],Y=y+nb[c][i][2]; char*o=&occ[(X*S+Y)*nc+d]; if(*o) continue;
    k[n+1]++; if(n+1<N){ *o=1; go(occ,d,X,Y,n+1,k); *o=0; } } }
static void*w(void*a){ int c=(int)(long)a; char*occ=calloc(S*S*nc,1); occ[(S/2*S+S/2)*nc+c]=1; unsigned long long k[64]={0}; go(occ,c,S/2,S/2,0,k); memcpy(cnt[c],k,sizeof k); free(occ); return 0; }
int main(int ac,char**av){ (void)ac; FILE*f=fopen(av[1],"r"); N=atoi(av[2]); if(fscanf(f,"%d",&nc)!=1) return 1;
  for(int c=0;c<nc;c++){ if(fscanf(f,"%d",&deg[c])!=1) return 1; for(int i=0;i<deg[c];i++) if(fscanf(f,"%d %d %d",&nb[c][i][0],&nb[c][i][1],&nb[c][i][2])!=3) return 1; }
  for(int c=0;c<nc;c+=4){ pthread_t t[4]; for(int j=0;j<4&&c+j<nc;j++) pthread_create(&t[j],0,w,(void*)(long)(c+j)); for(int j=0;j<4&&c+j<nc;j++) pthread_join(t[j],0); }
  for(int c=0;c<nc;c++){ printf("%d deg %d:",c,deg[c]); for(int n=1;n<=N;n++) printf(" %llu",cnt[c][n]); printf("\n"); } }
