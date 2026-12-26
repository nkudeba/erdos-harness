// referee's count of irreducible bridges: usage irb TABLE HEIGHTS N THREADS
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <thread>
#include <atomic>
#include <cstring>
#include <algorithm>
#include <array>
using namespace std; typedef unsigned long long u64; int n,N; vector<vector<int>> dl; vector<int> cl; vector<long> ht; const int W=128; long D=0;
struct Job{int len;int v[12];};
struct T{ vector<char> on; int s[64]; long h0; vector<vector<u64>> F; int c0; vector<Job>*out=nullptr; int stop=0;
 // cut[] : stack of current cut candidates (indices j>=1 with h(s_j)=max of prefix and everything later strictly higher), heights increasing
 void go(int m,long M,const long*cut,int nc){ int a=s[m]; long h=ht[a];
   if(m>=1&&h==M){ int inner=nc; if(nc&&cut[nc-1]==h) inner--; if(inner==0) F[m][cl[a]]++; }
   if(m==N) return; if(out&&m==stop){Job j;j.len=m;memcpy(j.v,s,sizeof(int)*(m+1));out->push_back(j);return;}
   for(int d:dl[cl[a]]){ int z=a+d; if(on[z])continue; long hz=ht[z]; if(hz<=h0)continue; long M2=max(M,hz); long c2[64]; int k=0; while(k<nc&&cut[k]<hz){c2[k]=cut[k];k++;}
     if(hz>M) c2[k++]=hz; else if(hz==M){ /* prefix condition holds with equality: earlier equal candidate was dropped above */ c2[k++]=hz; }
     // steps still needed: kill the lowest cut candidate below the top, then climb back to the maximum
     long need=0; int low=-1; if(k&&!(k==1&&c2[0]==hz&&hz==M2)) low=0;
     if(low==0) need=(hz-c2[0]+D-1)/D+(M2-c2[0]+D-1)/D; else need=(M2-hz+D-1)/D;
     if(m+1+need>N) continue;
     on[z]=1;s[m+1]=z;go(m+1,M2,c2,k);on[z]=0; } } };
int main(int ac,char**av){ FILE*f=fopen(av[1],"r"); if(fscanf(f,"%d",&n)!=1)return 1; vector<vector<array<int,3>>> G(n); for(auto&g:G){int d;if(fscanf(f,"%d",&d)!=1)return 1;g.resize(d);for(auto&e:g)if(fscanf(f,"%d %d %d",&e[0],&e[1],&e[2])!=3)return 1;} fclose(f);
 f=fopen(av[2],"r"); long A,B;vector<long>H(n); if(fscanf(f,"%ld %ld",&A,&B)!=2)return 1; for(auto&x:H)if(fscanf(f,"%ld",&x)!=1)return 1; N=atoi(av[3]);int TH=atoi(av[4]);
 dl.resize(n);for(int c=0;c<n;c++)for(auto&e:G[c]){dl[c].push_back(e[0]-c+n*(e[1]+W*e[2]));D=max(D,labs(A*e[1]+B*e[2]+H[e[0]]-H[c]));}
 cl.resize(n*W*W);ht.resize(n*W*W);for(int y=0;y<W;y++)for(int x=0;x<W;x++)for(int c=0;c<n;c++){int i=c+n*(x+W*y);cl[i]=c;ht[i]=A*(x-W/2)+B*(y-W/2)+H[c];}
 vector<Job> J; vector<vector<vector<u64>>> Tot(n,vector<vector<u64>>(N+1,vector<u64>(n,0))); vector<int> start;
 for(int c=0;c<n;c++){T t;t.on.assign(n*W*W,0);t.F.assign(N+1,vector<u64>(n,0));t.s[0]=c+n*(W/2+W*(W/2));t.on[t.s[0]]=1;t.h0=ht[t.s[0]];t.out=&J;t.stop=min(9,N);t.go(0,t.h0,nullptr,0);for(int m=0;m<=N;m++)for(int d=0;d<n;d++)Tot[c][m][d]+=t.F[m][d]; }
 // the prefixes of length stop were counted (as end points) above; continue each without counting its end again
 atomic<size_t> nx(0); vector<thread> th; vector<vector<vector<vector<u64>>>> R(TH,vector<vector<vector<u64>>>(n,vector<vector<u64>>(N+1,vector<u64>(n,0))));
 if(N>9) for(int t=0;t<TH;t++)th.emplace_back([&,t]{T w;w.on.assign(n*W*W,0);w.F.assign(N+1,vector<u64>(n,0));for(;;){size_t i=nx.fetch_add(1);if(i>=J.size())break;auto&j=J[i];int c0=cl[j.v[0]];for(auto&r:w.F)fill(r.begin(),r.end(),0);
     for(int k=0;k<=j.len;k++){w.s[k]=j.v[k];w.on[j.v[k]]=1;} w.h0=ht[j.v[0]]; long M=w.h0,cut[64];int k2=0; for(int k=1;k<=j.len;k++){long h=ht[j.v[k]];while(k2&&cut[k2-1]>=h)k2--;if(h>=M){M=h;cut[k2++]=h;}}
     w.go(j.len,M,cut,k2); { long h=ht[j.v[j.len]]; if(h==M){int inner=k2;if(k2&&cut[k2-1]==h)inner--;if(!inner)w.F[j.len][cl[j.v[j.len]]]--;} }
     for(int k=0;k<=j.len;k++)w.on[j.v[k]]=0; for(int m=0;m<=N;m++)for(int d=0;d<n;d++)R[t][c0][m][d]+=w.F[m][d];}});
 for(auto&t:th)t.join(); for(auto&r:R)for(int c=0;c<n;c++)for(int m=0;m<=N;m++)for(int d=0;d<n;d++)Tot[c][m][d]+=r[c][m][d];
 for(int m=1;m<=N;m++)for(int c=0;c<n;c++)for(int d=0;d<n;d++)if(Tot[c][m][d])printf("%d %d %d %llu\n",m,c,d,Tot[c][m][d]); }
