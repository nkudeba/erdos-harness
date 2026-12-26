// Referee's own decision program: is c = sum_e delta_e D_e(w) upward?  All deciding arithmetic in integers.
// input (stdin): nT nI nE mode ncol ; per edge: u v dint ; then per edge per col-table (see prep.py)
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 K; typedef uint64_t u64; typedef __int128 I; typedef int64_t i64;
static const int FB=60; 
static inline u64 ml(u64 a,u64 b){return (u64)(((K)a*b)>>FB);} static inline u64 mh(u64 a,u64 b){K p=(K)a*b;return (u64)(p>>FB)+((p&((((K)1)<<FB)-1))!=0);}
static inline int gt(K k,int s){return (int)((k>>(5*s))&31);} // 0 = absent, else label+1
static inline K st(K k,int s,int v){return (k&~((K)31<<(5*s)))|((K)v<<(5*s));}
static int NS;
static K canon(K k){int mp[32];memset(mp,0,sizeof mp);K r=0;for(int s=0;s<NS;s++){int l=gt(k,s);if(!l)continue;if(!mp[l])mp[l]=s+1;r=st(r,s,mp[l]);}return r;}
static K mergeK(K k,int a,int b){int x=gt(k,a),y=gt(k,b);if(x>y)swap(x,y);for(int s=0;s<NS;s++)if(gt(k,s)==y)k=st(k,s,x);return k;}
struct Flow{ int n; vector<i64> ex; vector<int> ps,to,rs,ra,from; vector<i64> f; };
int main(int argc,char**argv){
  int nT,nI,nE,mode,nc;double tm0=clock(); if(scanf("%d %d %d %d %d",&nT,&nI,&nE,&mode,&nc)!=5)return 2;
  vector<int>U(nE),V(nE);vector<i64>D(nE);
  for(int e=0;e<nE;e++){long long d;if(scanf("%d %d %lld",&U[e],&V[e],&d)!=3)return 2;D[e]=d;}
  // weights: tables wl/wh (open), vl/vh (closed) per edge, per column.
  vector<vector<u64>>wl(nE,vector<u64>(nc)),wh=wl,vl=wl,vh=wl;
  for(int e=0;e<nE;e++)for(int c=0;c<nc;c++){unsigned long long a,b,x,y;if(scanf("%llu %llu %llu %llu",&a,&b,&x,&y)!=4)return 2;wl[e][c]=a;wh[e][c]=b;vl[e][c]=x;vh[e][c]=y;}
  // conversion matrix (integers) for mode 1
  int nb;if(scanf("%d",&nb)!=1)return 2;vector<vector<i64>>M(nb,vector<i64>(nc));for(auto&r:M)for(auto&x:r){long long y;if(scanf("%lld",&y)!=1)return 2;x=y;}
  vector<int>slot(nT+nI,-1),last(nT+nI,-1);for(int e=0;e<nE;e++){last[U[e]]=e;last[V[e]]=e;}
  vector<bool>used(32,false);for(int i=0;i<nT;i++){used[i]=true;slot[i]=i;} NS=25;
  // six quantities: P lo/hi, Q+ lo/hi, Q- lo/hi, stored per state [6*nc]
  vector<K>key(1);K k0=0;for(int i=0;i<nT;i++)k0=st(k0,i,i+1);key[0]=k0;
  vector<u64>A(6*nc,0),Bf; u64 one=(u64)1<<FB; if(mode==0){A[0]=A[nc]=one;} else for(int c=0;c<nc;c++)A[c]=A[nc+c]=one;
  size_t peak=1;
  auto tab=[&](int n1,vector<u64>&al,vector<u64>&ah,vector<u64>&bl,vector<u64>&bh){ // degree elevation factors (n1-k)/n1 , k/n1
    al.assign(nc,0);ah=al;bl=al;bh=al;for(int k=0;k<=n1&&k<nc;k++){K x=((K)(n1-k)<<FB);al[k]=x/n1;ah[k]=(x+n1-1)/n1;K y=((K)k<<FB);bl[k]=y/n1;bh[k]=(y+n1-1)/n1;}};
  // mode 0: weights w0 (col 0) and w1 (col 1) of the segment ends; Bernstein coefficients, normalised
  auto lin=[&](const u64*s,u64*d,u64 a,u64 b,int n1,bool hi,const vector<u64>&fa,const vector<u64>&fb){ // d += s * linear (a at z=-1,b at z=1); n1 = new degree
    if(hi){for(int k=0;k<=n1;k++){u64 r=0;if(k<n1&&s[k])r+=mh(mh(s[k],a),fa[k]);if(k&&s[k-1])r+=mh(mh(s[k-1],b),fb[k]);d[k]+=r;}}
    else {for(int k=0;k<=n1;k++){u64 r=0;if(k<n1&&s[k])r+=ml(ml(s[k],a),fa[k]);if(k&&s[k-1])r+=ml(ml(s[k-1],b),fb[k]);d[k]+=r;}}};
  for(int e=0;e<nE;e++){
    for(int v:{U[e],V[e]})if(slot[v]<0){int s=nT;while(used[s])s++;if(s>=NS){puts("slots");return 3;}used[s]=true;slot[v]=s;for(auto&k:key)k=st(k,s,s+1);}
    int a=slot[U[e]],b=slot[V[e]];vector<int>gone;for(int v:{U[e],V[e]})if(v>=nT&&last[v]==e)gone.push_back(slot[v]);
    size_t n=key.size();vector<K>k1(n),k2(n);vector<char>con(n);
    for(size_t i=0;i<n;i++){K k=key[i];con[i]=gt(k,a)==gt(k,b);K m=con[i]?k:mergeK(k,a,b);for(int g:gone){k=st(k,g,0);m=st(m,g,0);}k1[i]=canon(k);k2[i]=canon(m);}
    vector<K>nk(k1);nk.insert(nk.end(),k2.begin(),k2.end());sort(nk.begin(),nk.end());nk.erase(unique(nk.begin(),nk.end()),nk.end());peak=max(peak,nk.size());
    Bf.assign(nk.size()*6*nc,0);
    u64 dp=D[e]>0?((u64)D[e])<<(FB-24):0,dm=D[e]<0?((u64)-D[e])<<(FB-24):0;
    vector<u64>fa,ga,fb,gb,ha,ia,hb,ib;if(mode==0){tab(e+1,fa,ga,fb,gb);tab(max(e,1),ha,ia,hb,ib);}
    bool lastE=(e==nE-1);
    for(size_t i=0;i<n;i++){u64*s=&A[i*6*nc];size_t j1=lower_bound(nk.begin(),nk.end(),k1[i])-nk.begin(),j2=lower_bound(nk.begin(),nk.end(),k2[i])-nk.begin();u64*x=&Bf[j1*6*nc],*y=&Bf[j2*6*nc];
      if(mode==1){
        if(con[i]){for(int c=0;c<6*nc;c++)x[c]+=s[c];continue;}
        for(int c=0;c<nc;c++){u64 pl=s[c],ph=s[nc+c];
          x[c]+=ml(pl,vl[e][c]);x[nc+c]+=mh(ph,vh[e][c]);y[c]+=ml(pl,wl[e][c]);y[nc+c]+=mh(ph,wh[e][c]);
          for(int q=2;q<6;q+=2){u64 l=s[q*nc+c],h=s[(q+1)*nc+c];x[q*nc+c]+=ml(l,vl[e][c]);x[(q+1)*nc+c]+=mh(h,vh[e][c]);y[q*nc+c]+=ml(l,wl[e][c]);y[(q+1)*nc+c]+=mh(h,wh[e][c]);}
          // derivative: +delta on open, -delta on closed
          y[2*nc+c]+=ml(pl,dp);y[3*nc+c]+=mh(ph,dp);x[4*nc+c]+=ml(pl,dp);x[5*nc+c]+=mh(ph,dp);
          x[2*nc+c]+=ml(pl,dm);x[3*nc+c]+=mh(ph,dm);y[4*nc+c]+=ml(pl,dm);y[5*nc+c]+=mh(ph,dm);}
      }else{ // P has degree e, Q degree e-1
        if(con[i]){ if(!lastE){lin(s,x,one,one,e+1,false,fa,fb);lin(s+nc,x+nc,one,one,e+1,true,ga,gb);}
          if(e>0)for(int q=2;q<6;q++)lin(s+q*nc,x+q*nc,one,one,e,q&1,(q&1)?ia:ha,(q&1)?ib:hb);continue;}
        if(!lastE){lin(s,x,vl[e][0],vl[e][1],e+1,false,fa,fb);lin(s+nc,x+nc,vh[e][0],vh[e][1],e+1,true,ga,gb);
          lin(s,y,wl[e][0],wl[e][1],e+1,false,fa,fb);lin(s+nc,y+nc,wh[e][0],wh[e][1],e+1,true,ga,gb);}
        if(e>0)for(int q=2;q<6;q++){bool h=q&1;lin(s+q*nc,x+q*nc,h?vh[e][0]:vl[e][0],h?vh[e][1]:vl[e][1],e,h,h?ia:ha,h?ib:hb);lin(s+q*nc,y+q*nc,h?wh[e][0]:wl[e][0],h?wh[e][1]:wl[e][1],e,h,h?ia:ha,h?ib:hb);}
        for(int c=0;c<=e;c++){u64 pl=s[c],ph=s[nc+c];
          y[2*nc+c]+=ml(pl,dp);y[3*nc+c]+=mh(ph,dp);x[4*nc+c]+=ml(pl,dp);x[5*nc+c]+=mh(ph,dp);
          x[2*nc+c]+=ml(pl,dm);x[3*nc+c]+=mh(ph,dm);y[4*nc+c]+=ml(pl,dm);y[5*nc+c]+=mh(ph,dm);}
      }}
    key.swap(nk);A.swap(Bf);for(int v:{U[e],V[e]})if(v>=nT&&last[v]==e){used[slot[v]]=false;}
  }
  Bf.clear();Bf.shrink_to_fit();
  size_t n=key.size();double t1=(clock()-tm0)/CLOCKS_PER_SEC;
  // closure under all merges that stay inside the family of non-crossing partitions (cyclic order of the terminals 0..nT-1)
  auto nonx=[&](K k){for(int a=0;a<nT;a++)for(int b=a+1;b<nT;b++)if(gt(k,a)!=gt(k,b))for(int c=b+1;c<nT;c++)if(gt(k,c)==gt(k,a))for(int d=c+1;d<nT;d++)if(gt(k,d)==gt(k,b))return false;return true;};
  size_t bad=0;for(auto&k:key)if(!nonx(k))bad++;
  set<K>S(key.begin(),key.end());vector<K>q(key);  // add all coarsenings so that covers give the whole order
  for(size_t i=0;i<q.size();i++){vector<int>L;for(int s=0;s<nT;s++)if(gt(q[i],s)==s+1)L.push_back(s);for(size_t a=0;a<L.size();a++)for(size_t b=a+1;b<L.size();b++){K m=mergeK(q[i],L[a],L[b]);if(nonx(m)&&S.insert(m).second)q.push_back(m);}}
  vector<K>all(S.begin(),S.end());size_t N=all.size();vector<vector<int>>up(N);size_t nar=0;
  for(size_t i=0;i<N;i++){vector<int>L;for(int s=0;s<nT;s++)if(gt(all[i],s)==s+1)L.push_back(s);for(size_t a=0;a<L.size();a++)for(size_t b=a+1;b<L.size();b++){K m=mergeK(all[i],L[a],L[b]);auto it=lower_bound(all.begin(),all.end(),m);if(it!=all.end()&&*it==m){up[i].push_back(it-all.begin());nar++;}}}
  int fin=lower_bound(all.begin(),all.end(),k0)-all.begin();
  vector<int>ps(N+1,0),to(nar),fr(nar),ds(N+1,0),da(nar);{size_t c=0;for(size_t i=0;i<N;i++){ps[i]=c;for(int j:up[i]){to[c]=j;fr[c]=i;c++;}}ps[N]=c;for(size_t c=0;c<nar;c++)ds[to[c]+1]++;for(size_t i=0;i<N;i++)ds[i+1]+=ds[i];vector<int>pp(ds.begin(),ds.end()-1);for(size_t c=0;c<nar;c++)da[pp[to[c]]++]=c;}
  vector<int>pos(n);for(size_t i=0;i<n;i++)pos[i]=lower_bound(all.begin(),all.end(),key[i])-all.begin();
  printf("states %zu peak %zu crossing %zu family %zu covers %zu sweep %.1fs\n",n,peak,bad,N,nar,t1);
  if(argc>1&&!strcmp(argv[1],"dump")){for(size_t i=0;i<n;i++){for(int s=0;s<nT;s++)printf("%d%s",gt(key[i],s)-1,s<nT-1?",":" ");for(int c=0;c<nc;c++){u64*s=&A[i*6*nc];printf("%lld:%lld ",(long long)(s[2*nc+c]-s[5*nc+c]),(long long)(s[3*nc+c]-s[4*nc+c]));}puts("");}return 0;}
  int nok=0;double wm=1e9;double maxw=0;
  for(int b=0;b<nb;b++){
    vector<i64>ex(N,0);I tot=0;double width=0;
    // scale: sum |M| factor removed by a shift with floor
    I sm=0;for(int c=0;c<nc;c++)sm+=M[b][c]<0?-(I)M[b][c]:(I)M[b][c];int sh=0;while((sm>>sh)>0)sh++; // |value| < 2^63*2^sh ; one more bit pair for sums
    sh+=2; if(mode==0)sh=2;
    for(size_t i=0;i<n;i++){u64*s=&A[i*6*nc];I lo=0,hi=0;for(int c=0;c<nc;c++){I m=M[b][c];if(!m)continue;I l=(I)s[2*nc+c]-(I)s[5*nc+c],h=(I)s[3*nc+c]-(I)s[4*nc+c];if(m>0){lo+=m*l;hi+=m*h;}else{lo+=m*h;hi+=m*l;}}
      i64 v=(i64)(lo>>sh);width+=(double)((hi-lo)>>sh);if(pos[i]!=fin){ex[pos[i]]=v;tot+=v;}}
    // finest gets minus the rest
    if(tot<0){printf("coef %d NOT UPWARD (finest gains)\n",b);continue;} ex[fin]=-(i64)tot;
    double massdown=0;for(i64 v:ex)if(v<0)massdown-=(double)v;maxw=max(maxw,width/massdown);
    vector<i64>e2(ex),f(nar,0);vector<int>lev(N),cur(2*0+N),cq(N);
    // Dinic: excess nodes e2<0 are sources (mass must leave upward), e2>0 sinks
    int ph=0;bool ok=false;size_t cutn=0;
    while(true){ph++;fill(lev.begin(),lev.end(),-1);size_t h=0,t=0;bool src=false,snk=false;
      // BFS backward from sinks: lev = distance to a sink in the residual graph
      for(size_t i=0;i<N;i++){if(e2[i]>0){lev[i]=0;cq[t++]=i;}if(e2[i]<0)src=true;}
      if(!src){ok=true;break;}
      while(h<t){int x=cq[h++]; // arcs y->x residual: up arcs y->x always; reverse arcs of up arcs x->y with f>0
        for(int p=ds[x];p<ds[x+1];p++){int y=fr[da[p]];if(lev[y]<0){lev[y]=lev[x]+1;if(e2[y]<0)snk=true;cq[t++]=y;}}
        for(int c=ps[x];c<ps[x+1];c++)if(f[c]>0){int y=to[c];if(lev[y]<0){lev[y]=lev[x]+1;if(e2[y]<0)snk=true;cq[t++]=y;}}}
      if(!snk){for(size_t i=0;i<N;i++)if(lev[i]<0)cutn++;break;}
      for(size_t i=0;i<N;i++)cur[i]=0;
      vector<int>pa;vector<int>pn;
      for(size_t s0=0;s0<N;s0++)while(e2[s0]<0&&lev[s0]>0){ // DFS along decreasing lev
        pa.clear();pn.clear();pn.push_back(s0);bool found=false;
        while(true){int x=pn.back();if(e2[x]>0){found=true;break;}
          int du=ps[x+1]-ps[x],dd=ds[x+1]-ds[x];bool adv=false;
          while(cur[x]<du+dd){int ci=cur[x];if(ci<du){int c=ps[x]+ci,y=to[c];if(lev[y]==lev[x]-1){pa.push_back(c+1);pn.push_back(y);adv=true;break;}}
            else{int c=da[ds[x]+ci-du],y=fr[c];if(f[c]>0&&lev[y]==lev[x]-1){pa.push_back(-(c+1));pn.push_back(y);adv=true;break;}}
            cur[x]++;}
          if(!adv){lev[x]=-2;pn.pop_back();if(pn.empty())break;pa.pop_back();cur[pn.back()]++;}}
        if(!found)break;
        i64 am=min(-e2[s0],e2[pn.back()]);for(int p:pa)if(p<0)am=min(am,f[-p-1]);
        for(int p:pa){if(p>0)f[p-1]+=am;else f[-p-1]-=am;}
        e2[s0]+=am;e2[pn.back()]-=am;}
      if(ph>5000){printf("phase limit\n");break;}}
    if(ok){ // independent verification of the flow: divergence <= ex off the finest, arcs nonnegative
      vector<I>dv(N,0);bool g=true;for(size_t c=0;c<nar;c++){if(f[c]<0)g=false;dv[fr[c]]-=f[c];dv[to[c]]+=f[c];}
      for(size_t i=0;i<N;i++)if((int)i!=fin&&dv[i]>ex[i])g=false; if(g)nok++;else printf("coef %d FLOW CHECK FAILED\n",b);}
    else {I lossU=0;for(size_t i=0;i<N;i++)if(lev[i]==-1)lossU+=ex[i];printf("coef %d NOT UPWARD phases %d up-set size %zu value/moved %.3e\n",b,ph,cutn,(double)lossU/massdown);}
    (void)wm;
  }
  printf("RESULT %d of %d coefficients upward; rounding width/moved mass %.1e; time %.1fs\n",nok,nb,maxw,(clock()-tm0)/CLOCKS_PER_SEC);
}
