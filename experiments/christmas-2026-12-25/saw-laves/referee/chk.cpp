// Referee's checker, written from RESULTS.md (rules 1-5, (I), start condition) and the file format only.
// usage: chk LAT CERT plain|full THREADS            check a certificate
//        chk LAT CERT plain|full THREADS walk N LEN SEED   follow N random (doubly extendable) walks through the automaton
#include <cstdio>
#include <unistd.h>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <random>
#include <functional>
#include <array>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128; typedef unsigned u32;
#define DIE(...) do{printf("REJECTED: " __VA_ARGS__);puts("");fflush(stdout);_exit(1);}while(0)
const int W=160,OFF=80,MX=64;
int n; vector<int> deg; struct Dart{int d,x,y,rev,fp,fm;}; vector<vector<Dart>> nb; vector<double> px,py; double t1x,t1y,t2x,t2y;
int sg; vector<int> Tc,Tr,Tvo; int bits;
int NV; vector<int> cls; vector<float> X_,Y_; int dl[16][16];
inline int mk(int c,int x,int y){return c+n*((x+OFF)+W*(y+OFF));}
void loadlat(const char*fn){
  FILE*f=fopen(fn,"r"); if(!f||fscanf(f,"%d",&n)!=1) DIE("lattice file"); deg.resize(n);nb.resize(n);px.resize(n);py.resize(n);int md=0;
  for(int c=0;c<n;c++){ if(fscanf(f,"%d %lf %lf",&deg[c],&px[c],&py[c])!=3) DIE("lat"); md=max(md,deg[c]); nb[c].resize(deg[c]);
    for(auto&e:nb[c]) if(fscanf(f,"%d %d %d %d %d %d",&e.d,&e.x,&e.y,&e.rev,&e.fp,&e.fm)!=6) DIE("lat"); }
  if(fscanf(f,"%lf %lf %lf %lf %d",&t1x,&t1y,&t2x,&t2y,&sg)!=5) DIE("lat");
  Tc.resize(n);Tr.resize(n);Tvo.resize(n); for(int c=0;c<n;c++) if(fscanf(f,"%d %d %d",&Tc[c],&Tr[c],&Tvo[c])!=3) DIE("lat"); fclose(f);
  bits=1; while((1<<bits)<md) bits++;
  NV=n*W*W; cls.resize(NV);X_.resize(NV);Y_.resize(NV);
  for(int y=-OFF;y<W-OFF;y++)for(int x=-OFF;x<W-OFF;x++)for(int c=0;c<n;c++){int i=mk(c,x,y);cls[i]=c;X_[i]=px[c]+x*t1x+y*t2x;Y_[i]=py[c]+x*t1y+y*t2y;}
  for(int c=0;c<n;c++)for(int i=0;i<deg[c];i++){auto&e=nb[c][i]; if(abs(e.x)>1||abs(e.y)>1) DIE("offset"); dl[c][i]=(e.d-c)+n*(e.x+W*e.y);
     auto&r=nb[e.d][e.rev]; if(r.d!=c||r.x!=-e.x||r.y!=-e.y) DIE("reverse dart"); }
}
inline int dartto(int a,int b){int c=cls[a],D=b-a;for(int i=0;i<deg[c];i++) if(dl[c][i]==D) return i; return -1;}
// ---- file ----
#pragma pack(push,1)
struct Rec{u64 code;float x;};
#pragma pack(pop)
vector<Rec> rec; u64 P,Q; 
vector<vector<int>> Tn,Tb; // table: neighbour class and back dart, in table order
vector<vector<vector<u128>>> cn; // [r][c][b+1]
struct Off{u128 o;int l,c;}; vector<Off> offs; const u128 CAP=(u128)1<<100;
void codes(){
  Tn.resize(n);Tb.resize(n); vector<int> inv(n); for(int c=0;c<n;c++) inv[Tc[c]]=c;
  auto my=[&](int c,int i){int D=deg[Tc[c]];return ((Tr[c]+sg*i)%D+D)%D;};
  for(int c=0;c<n;c++){int D=deg[Tc[c]];for(int i=0;i<D;i++){auto&e=nb[Tc[c]][my(c,i)];int d=inv[e.d];int j=0;for(;j<deg[e.d];j++) if(my(d,j)==e.rev) break;Tn[c].push_back(d);Tb[c].push_back(j);}}
  cn.assign(48,vector<vector<u128>>(n)); for(int r=0;r<48;r++)for(int c=0;c<n;c++){int D=Tn[c].size();cn[r][c].assign(D+1,0);for(int b=-1;b<D;b++){u128 s=0;if(r==0)s=1;else for(int i=0;i<D;i++)if(i!=b)s+=cn[r-1][Tn[c][i]][Tb[c][i]+1];cn[r][c][b+1]=min(s,CAP);}}
  u128 o=0; for(int l=0;l<48;l++)for(int c=0;c<n;c++){bool rep=true;for(int k=0;k<c;k++) if(Tvo[k]==Tvo[c]) rep=false; if(!rep) continue; offs.push_back({o,l,c}); o=min(o+cn[l][c][0],CAP);} 
}
int decode(u64 code,int*w){ // vertex ids; returns number of steps, or -1
  int h=0; while(h+1<(int)offs.size()&&offs[h+1].o<=code) h++; u128 r=code-offs[h].o; int l=offs[h].l,c=offs[h].c,b=-1; if(r>=cn[l][c][0]) return -1;
  w[0]=mk(Tc[c],0,0);
  for(int k=0;k<l;k++){int D=Tn[c].size(),i=0;for(;i<D;i++){if(i==b)continue;u128 z=cn[l-k-1][Tn[c][i]][Tb[c][i]+1];if(r<z)break;r-=z;} if(i==D) return -1;
    int g=Tc[c],m=((Tr[c]+sg*i)%deg[g]+deg[g])%deg[g]; if(cls[w[k]]!=g) return -1; w[k+1]=w[k]+dl[g][m]; int nc=Tn[c][i];b=Tb[c][i];c=nc;}
  return l;
}
// ---- keys: canonical under the automorphism group. A walk is determined up to automorphism by the orbit of its first flag and its turns.
struct Keys{ int M; u64 dummy; int f[MX],g[MX]; u128 tp,tm; int tps[MX];
  void set(const int*w,int m){M=m;tp=tm=0;for(int k=0;k<m;k++){f[k]=dartto(w[k],w[k+1]); if(f[k]<0){printf("BUG not a walk\n");_exit(3);} g[k+1]=nb[cls[w[k]]][f[k]].rev;}
    for(int k=1;k<m;k++){int D=deg[cls[w[k]]];int t=f[k]-g[k]; if(t<0)t+=D; tp=tp<<bits|(unsigned)t; tm=tm<<bits|(unsigned)(D-t);} }
  u128 key(const int*w,int a){ // suffix starting at a, M-a>=1 steps
    int c=cls[w[a]],L=M-a; u128 mask=(((u128)1)<<(bits*(L-1)))-1; auto&e=nb[c][f[a]];
    u128 A=((u128)e.fp<<112)|(tp&mask),B=((u128)e.fm<<112)|(tm&mask); return ((u128)L<<120)|min(A,B);} };
// hash
struct Ent{u64 a,b;float x;u32 i;}; vector<Ent> H; u64 HM; const float NONE=-1;
inline u64 hs(u128 k){u64 a=k>>64,b=(u64)k;a^=b*0x9E3779B97F4A7C15ull;a^=a>>29;a*=0xBF58476D1CE4E5B9ull;a^=a>>32;a*=0x94D049BB133111EBull;return a^(a>>31);}
inline float look(u128 k){u64 a=k>>64,b=(u64)k;for(u64 h=hs(k)&HM;;h=(h+1)&HM){auto&e=H[h];if(e.x==NONE)return NONE;if(e.a==a&&e.b==b)return e.x;}}
int emin=1000; inline u128 toint(float x){int e;float m=frexpf(x,&e);u128 v=(u128)(u32)ldexpf(m,24);return v<<(e-24-emin);}
bool plain; int maxsteps=0,minsteps=1000;
struct Ctx{
  vector<signed char> pos; vector<u32> st; u32 stamp=0; vector<int> stk;
  Ctx():pos(NV,-1),st(NV,0){}
  void put(const int*w,int m){for(int i=0;i<=m;i++)pos[w[i]]=i;} void clr(const int*w,int m){for(int i=0;i<=m;i++)pos[w[i]]=-1;}
  // is there an infinite path from s avoiding all other marked vertices? false only if the component was exhausted
  bool escapes(int s,const int*w,int m){ float cx=0,cy=0;for(int i=0;i<=m;i++){cx+=X_[w[i]];cy+=Y_[w[i]];}cx/=m+1;cy/=m+1;float R=0;for(int i=0;i<=m;i++){float a=X_[w[i]]-cx,b=Y_[w[i]]-cy;R=max(R,a*a+b*b);} R=sqrtf(R)+2.5f;R*=R;
    stamp++;stk.clear();stk.push_back(s);st[s]=stamp;
    while(!stk.empty()){int a=stk.back();stk.pop_back();int c=cls[a];float dd[16];int q[16],k=0;
      for(int i=0;i<deg[c];i++){int z=a+dl[c][i];if(st[z]==stamp||pos[z]>=0)continue;st[z]=stamp;float u=X_[z]-cx,v=Y_[z]-cy,d=u*u+v*v;if(d>R)return true;int j=k++;while(j&&dd[j-1]>d){dd[j]=dd[j-1];q[j]=q[j-1];j--;}dd[j]=d;q[j]=z;}
      for(int i=0;i<k;i++)stk.push_back(q[i]);}
    return false;}
  // vertices blocked by w (marked in pos): off w, at most one neighbour off w, not adjacent to either end
  void blocked(const int*w,int m,vector<int>&B){ stamp++; for(int i=0;i<=m;i++){int a=w[i],c=cls[a];for(int j=0;j<deg[c];j++){int u=a+dl[c][j];if(pos[u]>=0||st[u]==stamp)continue;st[u]=stamp;int o=0,cu=cls[u];bool bad=false;
      for(int k=0;k<deg[cu];k++){int z=u+dl[cu][k];if(pos[z]<0){if(++o>1)break;}else if(z==w[0]||z==w[m])bad=true;} if(o<=1&&!bad)B.push_back(u);}}}
  // all one-replacement walks of w: chord (i,j) or bypass (i,u,j)
  template<class F> void repl(const int*w,int m,const vector<int>&B,F fn){ int s[MX];
    for(int i=0;i<m;i++){int a=w[i],c=cls[a];for(int k=0;k<deg[c];k++){int j=pos[a+dl[c][k]];if(j>=i+2){memcpy(s,w,sizeof(int)*(i+1));memcpy(s+i+1,w+j,sizeof(int)*(m-j+1));fn(s,i+1+m-j);}}}
    for(int u:B){int c=cls[u],q[16],k=0;for(int j=0;j<deg[c];j++){int p=pos[u+dl[c][j]];if(p>=0)q[k++]=p;}
      for(int a=0;a<k;a++)for(int b=0;b<k;b++)if(q[b]>=q[a]+2){int i=q[a],j=q[b];memcpy(s,w,sizeof(int)*(i+1));s[i+1]=u;memcpy(s+i+2,w+j,sizeof(int)*(m-j+1));fn(s,i+2+m-j);}}
  }
  Keys K;
  float suffix(const int*w,int m,bool all,int*arg=nullptr){ K.set(w,m);float best=NONE;for(int a=max(0,m-maxsteps);a<m;a++){float x=look(K.key(w,a));if(x!=NONE&&(best==NONE||x<best)){best=x;if(arg)*arg=a;if(!all)return best;}}return best;}
  // least X over the images reached with at most lev replacements; keep = the walk of the winner
  float image(const int*w,int m,int lev,bool all,int*keep=nullptr,int*kl=nullptr){ // pos must mark w
    float best=NONE; auto tryw=[&](const int*s,int l){int a=0;float x=suffix(s,l,all,&a);if(x!=NONE&&(best==NONE||x<best)){best=x;if(keep){*kl=l-a;memcpy(keep,s+a,sizeof(int)*(l-a+1));}}};
    tryw(w,m); if(!lev) return best;
    vector<int> B; if(!plain) blocked(w,m,B); vector<vector<int>> L1; repl(w,m,B,[&](const int*s,int l){tryw(s,l);if(lev>1)L1.emplace_back(s,s+l+1);});
    if(lev>1&&!L1.empty()){ clr(w,m); for(auto&s:L1){int l=s.size()-1;put(s.data(),l);vector<int> B2; if(!plain){blocked(s.data(),l,B2);for(int u:B)if(pos[u]<0&&find(B2.begin(),B2.end(),u)==B2.end())B2.push_back(u);} repl(s.data(),l,B2,tryw);clr(s.data(),l);} put(w,m);}
    return best;}
};
void par(int T,u64 N,const function<void(u64,u64,int)>&f){ atomic<u64> nx(0); vector<thread> th; for(int t=0;t<T;t++)th.emplace_back([&,t]{for(;;){u64 a=nx.fetch_add(4096);if(a>=N)break;f(a,min(N,a+4096),t);}});for(auto&t:th)t.join();}
#include <functional>
int main(int ac,char**av){
  setvbuf(stdout,0,_IOLBF,0); if(ac<5) return 2; loadlat(av[1]); plain=!strcmp(av[3],"plain"); int T=atoi(av[4]); codes();
  FILE*f=fopen(av[2],"rb"); if(!f) DIE("no file"); char hd[4096]; if(!fgets(hd,4096,f)) DIE("header"); u64 N; char nm[1000]; if(sscanf(hd,"%999s lambda %llu / %llu states %llu",nm,&P,&Q,&N)!=4) DIE("header %s",hd);
  if(!P||!Q||P>(1ull<<40)||Q>(1ull<<40)||N>200000000) DIE("header numbers"); rec.resize(N); if(fread(rec.data(),12,N,f)!=N||fgetc(f)!=EOF) DIE("file length"); fclose(f);
  vector<Ctx*> C; for(int t=0;t<T;t++)C.push_back(new Ctx);
  // pass 1: decode, self-avoiding, keys
  vector<u128> key(N); vector<int> lo(T,1000),hi(T,0); atomic<u64> bad(0); vector<int> em(T,1000),eM(T,-1000);
  par(T,N,[&](u64 a,u64 b,int t){auto&c=*C[t];int w[MX];for(u64 i=a;i<b;i++){int m=decode(rec[i].code,w);bool ok=m>=1; float x=rec[i].x; if(!(x>0)||!std::isfinite(x)||x<1e-30f)ok=false; if(ok){for(int k=0;k<=m;k++){if(c.pos[w[k]]>=0){ok=false;m=k-1;break;}c.pos[w[k]]=k;}c.clr(w,m);}
     if(!ok){bad++;continue;} if((m-1)*bits>110){bad++;continue;} c.K.set(w,m);key[i]=c.K.key(w,0);lo[t]=min(lo[t],m);hi[t]=max(hi[t],m);int e;frexpf(x,&e);em[t]=min(em[t],e-24);eM[t]=max(eM[t],e);}});
  if(bad) DIE("%llu records are not self-avoiding walks with a positive value",(u64)bad);
  for(int t=0;t<T;t++){minsteps=min(minsteps,lo[t]);maxsteps=max(maxsteps,hi[t]);emin=min(emin,em[t]);} int emax=*max_element(eM.begin(),eM.end()); if(emax-emin>70) DIE("range of values");
  u64 hz=1; while(hz<N*3/2+16) hz*=2; H.assign(hz,Ent{0,0,NONE,0}); HM=hz-1;
  for(u64 i=0;i<N;i++){u64 a=key[i]>>64,b=(u64)key[i];u64 h=hs(key[i])&HM;for(;H[h].x!=NONE;h=(h+1)&HM)if(H[h].a==a&&H[h].b==b) DIE("records %llu and %u are the same walk up to symmetry",i,H[h].i);H[h]=Ent{a,b,rec[i].x,(u32)i};}
  { vector<u128>().swap(key); }
  printf("%s: P/Q = %llu/%llu, %llu states, %d to %d steps, %s\n",av[2],P,Q,N,minsteps,maxsteps,plain?"plain":"full");
  if(ac>5&&!strcmp(av[5],"walk")){ // random long walks
    long long NW=atoll(av[6]);int LEN=atoi(av[7]);u64 seed=atoll(av[8]);atomic<long long> done(0),steps(0),refused(0),hit(0),lost(0),rej(0),shorter(0);
    par(T,(u64)NW*4096,[&](u64 a,u64 b,int t){ auto&c=*C[t]; mt19937_64 g(seed*1000003+a);
      int w[400]; // grow a walk of LEN steps, stepwise uniform among steps that do not trap the head; then require double extendability
      for(;;){ int cc=g()%n; w[0]=mk(cc,0,0); vector<char> on(NV,0); on[w[0]]=1; int L=0; bool ok=true; double drift=(g()%3)*0.15;
        while(L<LEN){int k=cls[w[L]];int q[16],qn=0;for(int i=0;i<deg[k];i++){int z=w[L]+dl[k][i];if(!on[z])q[qn++]=z;} if(!qn){ok=false;break;}
          int z=q[g()%qn]; if(drift>0&&(g()%1000)<1000*drift){ // prefer neighbours touching the walk: tight curls
              int bs=-1;for(int i=0;i<qn;i++){int cnt=0,cu=cls[q[i]];for(int j=0;j<deg[cu];j++)cnt+=on[q[i]+dl[cu][j]];if(cnt>bs){bs=cnt;z=q[i];}} }
          w[++L]=z;on[z]=1; float dx=X_[z]-X_[w[0]],dy=Y_[z]-Y_[w[0]]; if(dx*dx+dy*dy>900){break;} }
        if(!ok||L<LEN){rej++;continue;}
        // two vertex-disjoint paths from the two ends to infinity avoiding the walk: max flow 2 with split vertices on a window
        if(!plain){ // augmenting paths; vertex capacities 1
          float R=0;for(int i=0;i<=L;i++){float u=X_[w[i]]-X_[w[0]],v=Y_[w[i]]-Y_[w[0]];R=max(R,u*u+v*v);}R=sqrtf(R)+3;R*=R;
          auto out=[&](int z){float u=X_[z]-X_[w[0]],v=Y_[z]-Y_[w[0]];return u*u+v*v>R;};
          vector<int> nxt(NV,-1),prv(NV,-1); int flow=0; // unit flow: nxt[v] successor, prv[v] predecessor
          for(int src:{w[0],w[L]}){ // BFS over (v,side) side 0 = arrived at in-node, 1 = at out-node
            vector<int> par0(NV,-2),par1(NV,-2); vector<pair<int,int>> q; q.push_back({src,1});par1[src]=-1; int end=-1;
            for(size_t h=0;h<q.size()&&end<0;h++){auto[v,s]=q[h];
              if(s==1){ if(out(v)&&nxt[v]!=-3){end=v;break;} int k=cls[v];for(int i=0;i<deg[k];i++){int z=v+dl[k][i];if(on[z]||nxt[v]==z)continue;if(par0[z]==-2){par0[z]=v;q.push_back({z,0});}}
                 if(prv[v]!=-1&&par0[v]==-2){par0[v]=-10-v;q.push_back({v,0});} } // cancel through the vertex
              else { if(prv[v]==-1&&nxt[v]==-1){ if(par1[v]==-2){par1[v]=-10-v;q.push_back({v,1});} }
                 else { int p=prv[v]; if(p>=0&&par1[p]==-2){par1[p]=v;q.push_back({p,1});} } } }
            if(end<0)break; flow++; if(flow==2)break;
            // first path: simple BFS path, record it
            int v=end;nxt[v]=-3; // sink
            for(;;){int p0=par1[v];if(p0==-1)break; int p=par0[v];prv[v]=p;nxt[p]=v;v=p;} }
          for(int i=0;i<=L;i++){} if(flow<2){rej++;continue;} }
        // follow
        int m0=minsteps; if(L<=m0)DIE("walk too short"); vector<int> S(w,w+m0+1); bool good=true;
        { c.K.set(S.data(),m0); if(look(c.K.key(S.data(),0))==NONE){lost++;good=false;} }
        for(int s=m0;s<L&&good;s++){ int v=w[s+1]; int m=S.size()-1; int ws[MX]; memcpy(ws,S.data(),sizeof(int)*(m+1));
          if(find(S.begin(),S.end(),v)!=S.end()){hit++;good=false;break;} ws[m+1]=v;c.put(ws,m+1); steps++;
          if(!plain&&(!c.escapes(v,ws,m+1)||!c.escapes(ws[0],ws,m+1))){refused++;good=false;}
          int kp[MX],kl=0; float x=c.image(ws,m+1,2,true,kp,&kl); c.clr(ws,m+1); if(x==NONE){lost++;good=false;break;} S.assign(kp,kp+kl+1); bool vis=true; for(int z:S) if(find(w,w+s+2,z)==w+s+2) vis=false; if(!vis) shorter++; }
        done++; break; } });
    printf("  followed %lld walks of %d steps (%lld candidates rejected), %lld automaton steps, %lld states using a vertex the walk never visited; next vertex on the state: %lld, refused: %lld, no image: %lld\n",(long long)done,LEN,(long long)rej,(long long)steps,(long long)shorter,(long long)hit,(long long)refused,(long long)lost);
    return 0; }
  // start condition
  { auto&c=*C[0]; long long cnt=0,miss=0; vector<int> seen; int w[MX];
    function<void(int)> rec2=[&](int m){ if(m==minsteps){cnt++;c.K.set(w,m);if(look(c.K.key(w,0))==NONE)miss++;return;} int k=cls[w[m]];for(int i=0;i<deg[k];i++){int z=w[m]+dl[k][i];if(c.pos[z]>=0)continue;w[m+1]=z;c.pos[z]=m+1; if(plain||(c.escapes(z,w,m+1)&&c.escapes(w[0],w,m+1)))rec2(m+1);c.pos[z]=-1;}};
    for(int k=0;k<n;k++){w[0]=mk(k,0,0);c.pos[w[0]]=0;rec2(0);c.pos[w[0]]=-1;} printf("  start: %lld walks of %d steps from the %d classes, %lld not stored\n",cnt,minsteps,n,miss); if(miss) DIE("start condition"); }
  // (I)
  vector<array<u64,8>> ct(T); for(auto&a:ct)a.fill(0); atomic<u64> viol(0),noimg(0); mutex mu; vector<double> worst(T,0);
  par(T,N,[&](u64 a,u64 b,int t){auto&c=*C[t];auto&q=ct[t];int w[MX];for(u64 i=a;i<b;i++){int m=decode(rec[i].code,w);c.put(w,m);int k=cls[w[m]];int vs[16],vn=0;
     for(int j=0;j<deg[k];j++){int z=w[m]+dl[k][j];if(c.pos[z]>=0)continue;q[0]++;w[m+1]=z;c.pos[z]=m+1;if(!plain&&(!c.escapes(z,w,m+1)||!c.escapes(w[0],w,m+1)))q[1]++;else vs[vn++]=z;c.pos[z]=-1;}
     u128 rhs=(u128)P*toint(rec[i].x); bool ok=false,none=false; double rat=0; const int LV[4][2]={{0,0},{1,0},{2,0},{2,1}};
     for(int lv=0;lv<4&&!ok;lv++){u128 s=0;none=false;for(int j=0;j<vn;j++){w[m+1]=vs[j];c.pos[vs[j]]=m+1;float x=c.image(w,m+1,LV[lv][0],LV[lv][1]);c.pos[vs[j]]=-1;if(x==NONE){none=true;break;}s+=toint(x);} if(!none&&s*Q<=rhs){ok=true;q[2+lv]++;rat=(double)s*Q/(double)rhs;}
        if(lv==3&&!ok&&!none){lock_guard<mutex> g(mu);if(viol<3)printf("  violated: record %llu, sum/bound = %.9f\n",i,(double)s*Q/(double)rhs);}}
     worst[t]=max(worst[t],rat); if(!ok){viol++;if(none)noimg++;} c.clr(w,m);} });
  array<u64,8> S;S.fill(0);for(auto&a:ct)for(int k=0;k<8;k++)S[k]+=a[k];
  printf("  %llu steps, %llu refused; states settled at level 0..3: %llu %llu %llu %llu; largest sum/bound among accepted %.9f\n",S[0],S[1],S[2],S[3],S[4],S[5],*max_element(worst.begin(),worst.end()));
  if(viol) DIE("(I) fails for %llu states (%llu of them have a step without image)",(u64)viol,(u64)noimg);
  printf("ACCEPTED: mu <= %llu/%llu = %.7f\n",P,Q,(double)P/Q); }
