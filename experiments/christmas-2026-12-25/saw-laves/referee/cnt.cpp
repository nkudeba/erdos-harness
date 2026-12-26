// exact counts of self-avoiding walks from every vertex class, by plain depth-first search on the referee's lattice
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; typedef unsigned long long u64; int n; vector<int> deg; vector<vector<int>> dl; const int W=128; vector<char> on; vector<int> cl; int NM; vector<u64> C;
void go(int a,int m){ C[m]++; if(m==NM) return; int c=cl[a]; if(m==NM-1){int k=0;for(int d:dl[c])k+=!on[a+d];C[NM]+=k;return;} on[a]=1;for(int d:dl[c])if(!on[a+d])go(a+d,m+1);on[a]=0;}
int main(int ac,char**av){ FILE*f=fopen(av[1],"r"); double lim=atof(av[2]); double ub=atof(av[3]); if(fscanf(f,"%d",&n)!=1) return 1; dl.resize(n);double x;int ed=0;
 for(int c=0;c<n;c++){int d;if(fscanf(f,"%d %lf %lf",&d,&x,&x)!=3)return 1;ed+=d;for(int i=0;i<d;i++){int e,u,v,r,p,m;if(fscanf(f,"%d %d %d %d %d %d",&e,&u,&v,&r,&p,&m)!=6)return 1;dl[c].push_back(e-c+n*(u+W*v));}}
 on.assign(n*W*W,0);cl.resize(n*W*W);for(int i=0;i<n*W*W;i++)cl[i]=i%n;
 NM=(int)(log(lim)/log(ub)); vector<double> S(NM+1,0),M(NM+1,0);
 for(int c=0;c<n;c++){C.assign(NM+2,0);go(c+n*(W/2+W*(W/2)),0);printf(" class %d (degree %zu):",c,dl[c].size());for(int m=1;m<=NM;m++){printf(" %llu",C[m]);S[m]+=C[m];M[m]=max(M[m],(double)C[m]);}puts("");}
 double r=sqrt(S[NM]/S[NM-2]),r1=sqrt(S[NM-1]/S[NM-3]); double e=r/(1+11./32/(NM-1)),e1=r1/(1+11./32/(NM-2));
 printf(" n=%d: max_v c_n^(1/n)=%.5f  sqrt(c_n/c_n-2)=%.5f  corrected for gamma=43/32: %.5f (n-1: %.5f)   claimed upper bound %.7f %s\n",NM,pow(M[NM],1./NM),r,e,e1,ub,ub>e?"above":"BELOW"); }
