/* rup.c file.cnf file.drup : forward RUP check with two watched literals and deletion lines ("d ..."). Accepts only if the empty clause is derived. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
typedef struct{int *l;int n;int dead;}C;
static C *cs;static long nc,cc;static int nv;static signed char *val;static int *trail;static int nt,qh;
typedef struct{long*a;long n,c;}W;static W*wl;static long *hash_head,*hash_next;static long HS=1<<20;
#define IX(l) ((l)>0?2*(l):-2*(l)+1)
#define V(l) ((l)>0?val[l]:-val[-(l)])
static void wadd(int l,long c){W*w=&wl[IX(l)];if(w->n==w->c){w->c=w->c?2*w->c:4;w->a=realloc(w->a,w->c*sizeof(long));}w->a[w->n++]=c;}
static unsigned long hs(int*l,int n){unsigned long s=0,x=0,p=1;for(int i=0;i<n;i++){unsigned long u=(unsigned long)(IX(l[i]))*0x9E3779B97F4A7C15UL;s+=u;x^=u>>7;p*=u|1;}return (s^x^p)%HS;}
static int set(int l){if(V(l)>0)return 1;if(V(l)<0)return 0;val[l>0?l:-l]=l>0?1:-1;trail[nt++]=l;return 1;}
static int prop(void){while(qh<nt){int f=-trail[qh++];W*w=&wl[IX(f)];long j=0;for(long i=0;i<w->n;i++){long c=w->a[i];C*k=&cs[c];if(k->dead)continue;
  int*l=k->l;if(l[0]==f){l[0]=l[1];l[1]=f;}if(V(l[0])>0){w->a[j++]=c;continue;}int m=0;for(int t=2;t<k->n;t++)if(V(l[t])>=0){l[1]=l[t];l[t]=f;wadd(l[1],c);m=1;break;}
  if(m)continue;w->a[j++]=c;if(!set(l[0])){for(i++;i<w->n;i++)w->a[j++]=w->a[i];w->n=j;return 0;}}w->n=j;}return 1;}
static int cmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
static int norm(int*l,int n){qsort(l,n,sizeof(int),cmp);int m=0;for(int i=0;i<n;i++)if(!m||l[m-1]!=l[i])l[m++]=l[i];return m;}
static int top=1; /* top-level consistent */
static void add(int*l,int n){ if(nc==cc){cc=cc?2*cc:1024;cs=realloc(cs,cc*sizeof(C));hash_next=realloc(hash_next,cc*sizeof(long));}
  C*k=&cs[nc];k->l=malloc((n?n:1)*sizeof(int));memcpy(k->l,l,n*sizeof(int));k->n=n;k->dead=0;unsigned long h=hs(l,n);hash_next[nc]=hash_head[h];hash_head[h]=nc;
  if(n==0){top=0;nc++;return;} /* put non-false literals first */
  int a=0;for(int i=0;i<n&&a<2;i++)if(V(k->l[i])>=0){int t=k->l[a];k->l[a]=k->l[i];k->l[i]=t;a++;}
  if(n>1){wadd(k->l[0],nc);wadd(k->l[1],nc);} nc++;
  if(a==0){top=0;return;} if(a==1||n==1){ if(!set(k->l[0])||!prop())top=0; } }
static int readc(FILE*f,int*b,int*del){int ch;*del=0;do ch=getc(f);while(isspace(ch));if(ch==EOF)return -1;if(ch=='d'){*del=1;}else ungetc(ch,f);int n=0,x;while(fscanf(f,"%d",&x)==1&&x)b[n++]=x;return n;}
int main(int c,char**v){FILE*f=fopen(v[1],"r");long m;if(fscanf(f,"p cnf %d %ld",&nv,&m)!=2)return 2;val=calloc(nv+1,1);trail=malloc((nv+1)*sizeof(int));wl=calloc(2*nv+2,sizeof(W));
 hash_head=malloc(HS*sizeof(long));for(long i=0;i<HS;i++)hash_head[i]=-1;int*b=malloc((nv+10)*8);int d;for(long i=0;i<m;i++){int n=readc(f,b,&d);n=norm(b,n);int taut=0;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)if(b[p]==-b[q])taut=1;if(!taut)add(b,n);}fclose(f);
 long fixed=nt;(void)fixed;f=fopen(v[2],"r");long ln=0,dels=0,miss=0;int n;
 while(top&&(n=readc(f,b,&d))>=0){ln++;n=norm(b,n);
  if(d){unsigned long h=hs(b,n);long*p=&hash_head[h];while(*p>=0){C*k=&cs[*p];if(!k->dead&&k->n==n){int*t=malloc(n*4);memcpy(t,k->l,n*4);qsort(t,n,4,cmp);int e=!memcmp(t,b,n*4);free(t);
      if(e){ /* keep unit reasons: skip deletion if clause is unit under the top assignment */ int tr=0,un=0;for(int i=0;i<n;i++){if(V(b[i])>0)tr++;else if(V(b[i])==0)un++;} if(tr==1&&un==0){goto next;} k->dead=1;free(k->l);k->l=0;*p=hash_next[*p];dels++;goto next;}}p=&hash_next[*p];}miss++;goto next;}
  {int s=nt,ok=0;for(int i=0;i<n&&!ok;i++)if(!set(-b[i]))ok=1;if(!ok&&!prop())ok=1;while(nt>s){int l=trail[--nt];val[l>0?l:-l]=0;}qh=nt;
   if(!ok){printf("NOT RUP: line %ld\n",ln);return 1;}add(b,n);}
  next:;}
 printf("%s: %ld proof lines read, %ld deletions, %ld unmatched deletions: %s\n",v[1],ln,dels,miss,top?"NOT PROVED":"VERIFIED UNSAT");return top;}
