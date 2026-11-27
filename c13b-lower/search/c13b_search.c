/*
 * c13b_search.c -- branch-and-bound search producing a certificate for a lower bound on
 * area(conv(D u B_{n1}' u ... u B_{nk}')) over all placements, where D is the disc of
 * radius 1/2 at the origin and B_n is the regular Reuleaux n-gon of width 1.
 * This program is UNTRUSTED: it only proposes boxes, witnesses and weights. All claims are
 * re-checked by the independent verifiers in ../verify.
 *
 * usage: c13b_search BODIES KG TAU TEXCL TOPL NTHREADS OUTFILE [MARGIN]
 *   e.g.  c13b_search 3,5,7 64 0.836 0.25 12 28 cert.bin 2e-7
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

#define MAXB 6
#define MAXP 16
#define MAXPTS 8192
#define MD 65536
#define NCOARSE 1024
#define MAXW 24

static int NB, BN[MAXB], PIDX[MAXB][3], NP, KG;
static double TAU, TSEARCH, TEXCL;
static double DLO[MAXP], DHI[MAXP];

typedef struct { int body; double qx, qy; } BPt;
static BPt bpts[MAXPTS]; static int nbpts;
static double Rn(int n){ return 1.0/(2*cos(M_PI/(2.0*n))); }
static void body_point(int n, int id, double *x, double *y){
  double R=Rn(n);
  if(id<n){ *x=R*cos(2*M_PI*id/n); *y=R*sin(2*M_PI*id/n); return; }
  int j=(id-n)/(KG-1), g=(id-n)%(KG-1)+1;
  double th=2*M_PI*j/n, be=th+M_PI-M_PI/(2.0*n)+g*M_PI/(n*(double)KG);
  *x=R*cos(th)+cos(be); *y=R*sin(th)+sin(be);
}
typedef struct { double x,y; int idx; } HP;
static int cmpHP(const void*a,const void*b){const HP*p=a,*q=b; if(p->x!=q->x) return p->x<q->x?-1:1; if(p->y!=q->y) return p->y<q->y?-1:1; return 0;}
static HP disk_sorted[NCOARSE];
static void setup(int nb, const int *ns){
  NB=nb; NP=0; nbpts=0;
  for(int b=0;b<nb;b++){ BN[b]=ns[b]; PIDX[b][0]=NP++; PIDX[b][1]=NP++; PIDX[b][2]= b==0? -1: NP++;
    for(int id=0;id<ns[b]*KG;id++){ BPt p; p.body=b; body_point(ns[b],id,&p.qx,&p.qy); bpts[nbpts++]=p; } }
  for(int q=0;q<NCOARSE;q++){ double a=2*M_PI*q/NCOARSE; disk_sorted[q].x=0.5*cos(a); disk_sorted[q].y=0.5*sin(a); disk_sorted[q].idx=-1-q; }
  qsort(disk_sorted,NCOARSE,sizeof(HP),cmpHP);
}
static void place(const double *p, int b, double qx, double qy, double *X, double *Y){
  double ph = PIDX[b][2]>=0? p[PIDX[b][2]]:0.0, c=cos(ph), s=sin(ph);
  *X=p[PIDX[b][0]]+c*qx-s*qy; *Y=p[PIDX[b][1]]+s*qx+c*qy;
}
typedef struct { int type, pt, a, m; } Item;
typedef struct { int n; Item it[1024]; } Witness;
static double cross(double ax,double ay,double bx,double by){return ax*by-ay*bx;}
static __thread unsigned char BANNED[MAXPTS];
/* hull of (disc) u (unbanned body grid points) at configuration p, as witness */
static void witness_at(const double *p, Witness *W){
  static __thread HP pts[MAXPTS+NCOARSE], merged[MAXPTS+NCOARSE], hull[2*(MAXPTS+NCOARSE)];
  int np=0;
  for(int i=0;i<nbpts;i++){ if(BANNED[i]) continue; double X,Y; place(p,bpts[i].body,bpts[i].qx,bpts[i].qy,&X,&Y);
    if(X*X+Y*Y>0.25*(1+1e-12)){ pts[np].x=X; pts[np].y=Y; pts[np].idx=i; np++; } }
  qsort(pts,np,sizeof(HP),cmpHP);
  int i1=0,i2=0,m=0;
  while(i1<np||i2<NCOARSE){ if(i2>=NCOARSE || (i1<np && cmpHP(&pts[i1],&disk_sorted[i2])<0)) merged[m++]=pts[i1++]; else merged[m++]=disk_sorted[i2++]; }
  int k=0;
  for(int i=0;i<m;i++){ while(k>=2 && cross(hull[k-1].x-hull[k-2].x,hull[k-1].y-hull[k-2].y,merged[i].x-hull[k-2].x,merged[i].y-hull[k-2].y)<=0) k--; hull[k++]=merged[i]; }
  for(int i=m-2,t=k+1;i>=0;i--){ while(k>=t && cross(hull[k-1].x-hull[k-2].x,hull[k-1].y-hull[k-2].y,merged[i].x-hull[k-2].x,merged[i].y-hull[k-2].y)<=0) k--; hull[k++]=merged[i]; }
  k--;
  int start=-1; for(int i=0;i<k;i++) if(hull[i].idx>=0){start=i;break;}
  W->n=0;
  if(start<0){ W->it[0].type=1; W->it[0].a=0; W->it[0].m=MD-1; W->n=1; return; }
  for(int s=0;s<k;s++){
    HP *h=&hull[(start+s)%k];
    if(h->idx>=0){ Item it={0,h->idx,0,0}; W->it[W->n++]=it; }
    else { int e=s; while(e+1<k && hull[(start+e+1)%k].idx<0) e++;
      HP *prev=&hull[(start+s-1+k)%k], *next=&hull[(start+e+1)%k];
      double a1=atan2(prev->y,prev->x)+acos(0.5/hypot(prev->x,prev->y));
      double a2=atan2(next->y,next->x)-acos(0.5/hypot(next->x,next->y));
      double ia=floor(a1*MD/(2*M_PI)+0.5), ib=floor(a2*MD/(2*M_PI)+0.5);
      long mm=(long)(ib-ia); mm%=MD; if(mm<0) mm+=MD; long a=(long)ia%MD; if(a<0) a+=MD;
      if(mm<=MD/2+MD/4){ Item it={1,0,(int)a,(int)mm}; W->it[W->n++]=it; }
      s=e; }
  }
}
/* ---------- ball arithmetic (double, mirrors verifier semantics) ---------- */
typedef struct { double x,y,r; } V2;
typedef struct { double c,r; } S1;
static inline S1 crs(V2 a, V2 b){ S1 s; s.c=a.x*b.y-a.y*b.x; s.r=hypot(a.x,a.y)*b.r+hypot(b.x,b.y)*a.r+a.r*b.r; return s; }
typedef struct { int body, np, pk[3]; double qx,qy; V2 X, D[3], DD; } Vert;
typedef struct { double F, g[MAXP]; S1 H[MAXP][MAXP]; double mincross; } Taylor;
static void vert_moving(Vert *v, const double *c, const double *h, int b, double qx, double qy){
  int kp=PIDX[b][2]; double ph= kp>=0? c[kp]:0, hp= kp>=0? h[kp]:0;
  double hxy=hypot(h[PIDX[b][0]],h[PIDX[b][1]]), co=cos(ph), si=sin(ph), qn=hypot(qx,qy);
  double rx=co*qx-si*qy, ry=si*qx+co*qy;
  v->body=b; v->qx=qx; v->qy=qy; v->np= kp>=0?3:2; v->pk[0]=PIDX[b][0]; v->pk[1]=PIDX[b][1]; v->pk[2]=kp;
  v->X=(V2){c[PIDX[b][0]]+rx, c[PIDX[b][1]]+ry, hxy+qn*hp};
  v->D[0]=(V2){1,0,0}; v->D[1]=(V2){0,1,0};
  if(kp>=0){ v->D[2]=(V2){-ry,rx,qn*hp}; v->DD=(V2){-rx,-ry,qn*hp}; }
}
static void vert_fixed(Vert *v, int a){ double t=2*M_PI*(a%MD)/MD; v->body=-1; v->np=0; v->X=(V2){0.5*cos(t),0.5*sin(t),0}; }
static void Hadd(Taylor *T,int k,int l,S1 s){ T->H[k][l].c+=s.c; T->H[k][l].r+=s.r; if(k!=l){ T->H[l][k].c+=s.c; T->H[l][k].r+=s.r; } }
static void edge_same(Taylor *T, const Vert *a, const Vert *b, const double *c, const double *h){
  int B=a->body, kx=PIDX[B][0], ky=PIDX[B][1], kp=PIDX[B][2];
  double wx=b->qx-a->qx, wy=b->qy-a->qy, wn=hypot(wx,wy), ph= kp>=0? c[kp]:0, hp= kp>=0? h[kp]:0;
  double co=cos(ph), si=sin(ph), rx=co*wx-si*wy, ry=si*wx+co*wy, tx=c[kx], ty=c[ky];
  double axb=a->qx*b->qy-a->qy*b->qx;
  V2 tB={tx,ty,hypot(h[kx],h[ky])}, RwB={rx,ry,wn*hp};
  T->F+=0.5*(axb+tx*ry-ty*rx);
  S1 cr=crs(tB,RwB); double lo=axb+cr.c-cr.r; if(lo<T->mincross) T->mincross=lo;
  T->g[kx]+=0.5*ry; T->g[ky]-=0.5*rx;
  if(kp>=0){ T->g[kp]+=0.5*(tx*rx+ty*ry);
    Hadd(T,kx,kp,(S1){0.5*rx,0.5*wn*hp}); Hadd(T,ky,kp,(S1){0.5*ry,0.5*wn*hp});
    S1 s3=crs(tB,RwB); Hadd(T,kp,kp,(S1){-0.5*s3.c,0.5*s3.r}); }
}
static void edge(Taylor *T, const Vert *a, const Vert *b, const double *c, const double *h){
  if(a->body>=0 && a->body==b->body){ edge_same(T,a,b,c,h); return; }
  T->F+=0.5*(a->X.x*b->X.y-a->X.y*b->X.x);
  S1 cr=crs(a->X,b->X); double lo=cr.c-cr.r; if(lo<T->mincross) T->mincross=lo;
  for(int i=0;i<a->np;i++){ V2 d=a->D[i]; T->g[a->pk[i]]+=0.5*(d.x*b->X.y-d.y*b->X.x); }
  for(int i=0;i<b->np;i++){ V2 d=b->D[i]; T->g[b->pk[i]]+=0.5*(a->X.x*d.y-a->X.y*d.x); }
  if(a->np==3){ S1 s=crs(a->DD,b->X); Hadd(T,a->pk[2],a->pk[2],(S1){0.5*s.c,0.5*s.r}); }
  if(b->np==3){ S1 s=crs(a->X,b->DD); Hadd(T,b->pk[2],b->pk[2],(S1){0.5*s.c,0.5*s.r}); }
  for(int i=0;i<a->np;i++) for(int j=0;j<b->np;j++){ S1 s=crs(a->D[i],b->D[j]); Hadd(T,a->pk[i],b->pk[j],(S1){0.5*s.c,0.5*s.r}); }
}
static void taylor_of(const double *c, const double *h, const Witness *W, Taylor *T){
  static __thread Vert vs[2100]; static __thread int isrun[2100]; int nv=0; double runA=0;
  for(int i=0;i<W->n;i++){ const Item *it=&W->it[i];
    if(it->type==0){ vert_moving(&vs[nv],c,h,bpts[it->pt].body,bpts[it->pt].qx,bpts[it->pt].qy); isrun[nv++]=0; }
    else { vert_fixed(&vs[nv],it->a); isrun[nv++]=1; vert_fixed(&vs[nv],it->a+it->m); isrun[nv++]=0; runA+=it->m*sin(2*M_PI/MD)/8; } }
  memset(T,0,sizeof *T); T->mincross=1e9;
  for(int i=0;i<nv;i++){ if(isrun[i]) continue; edge(T,&vs[i],&vs[(i+1)%nv],c,h); }
  T->F+=runA;
}
static double taylor_lb(const Taylor *T, const double *h, double *loss){
  double L=T->F;
  for(int k=0;k<NP;k++){ double hk=h[k], G=fabs(T->g[k]), a=0.5*(T->H[k][k].c-T->H[k][k].r), m;
    if(a<=0 || G>=2*a*hk) m=-G*hk+a*hk*hk; else m=-G*G/(4*a);
    L+=m; loss[k]=-m; }
  for(int k=0;k<NP;k++) for(int l=0;l<NP;l++) if(k!=l){ double v=0.5*(fabs(T->H[k][l].c)+T->H[k][l].r)*h[k]*h[l]; L-=v; loss[k]+=v; }
  return L;
}
/* star check: returns number of offending point indices written to bad; -1 if irreparable */
static int witness_check(const double *c, const double *h, const Witness *W, int *bad){
  Taylor T; static __thread Vert vs[2100]; int isrun[2100], ptof[2100]; int nv=0, nb=0;
  for(int i=0;i<W->n;i++){ const Item *it=&W->it[i];
    if(it->type==0){ vert_moving(&vs[nv],c,h,bpts[it->pt].body,bpts[it->pt].qx,bpts[it->pt].qy); isrun[nv]=0; ptof[nv++]=it->pt; }
    else { vert_fixed(&vs[nv],it->a); isrun[nv]=1; ptof[nv++]=-1; vert_fixed(&vs[nv],it->a+it->m); isrun[nv]=0; ptof[nv++]=-1; } }
  double S=0; long runs=0, nobt=0; for(int i=0;i<W->n;i++) if(W->it[i].type==1) runs+=W->it[i].m;
  for(int i=0;i<nv;i++){ if(isrun[i]) continue; int j=(i+1)%nv;
    double cx=vs[i].X.x*vs[j].X.y-vs[i].X.y*vs[j].X.x, dt=vs[i].X.x*vs[j].X.x+vs[i].X.y*vs[j].X.y;
    if(dt>1e-12) S+=cx/(hypot(vs[i].X.x,vs[i].X.y)*hypot(vs[j].X.x,vs[j].X.y)); else nobt++;
    memset(&T,0,sizeof T); T.mincross=1e9; edge(&T,&vs[i],&vs[j],c,h);
    if(T.mincross<=1e-12){ int a=ptof[i], b=ptof[j];
      if(a<0 && b<0) return -1;
      bad[nb++] = a<0? b : b<0? a : (vs[i].X.x*vs[i].X.x+vs[i].X.y*vs[i].X.y < vs[j].X.x*vs[j].X.x+vs[j].X.y*vs[j].X.y ? a : b); } }
  if(nb==0 && !(S/4+0.5*nobt+(double)runs/MD < 2-1e-9)) return -1;
  return nb;
}
static int witness_valid(const double *p, const double *c, const double *h, Witness *W){
  memset(BANNED,0,nbpts); int bad[2100];
  for(int iter=0;iter<300;iter++){ witness_at(p,W); int nb=witness_check(c,h,W,bad); if(nb==0) return 1; if(nb<0) return 0; BANNED[bad[0]]=1; }
  return 0;
}
/* ---------- tiny simplex: max c.x s.t. A x <= b (b>=0), x>=0 ---------- */
static int simplex(int m, int n, double *A, double *b, double *c, double *x){
  int N=n+m; static __thread double T[64][160]; static __thread int basis[64];
  if(m>63||N+1>159) return -1;
  for(int i=0;i<m;i++){ for(int j=0;j<n;j++) T[i][j]=A[i*n+j]; for(int j=0;j<m;j++) T[i][n+j]=(i==j); T[i][N]=b[i]; basis[i]=n+i; }
  for(int j=0;j<n;j++) T[m][j]=-c[j]; for(int j=n;j<=N;j++) T[m][j]=0;
  for(int it=0;it<2000;it++){
    int e=-1; for(int j=0;j<N;j++) if(T[m][j]<-1e-14){e=j;break;}
    if(e<0) break;
    int l=-1; double best=1e300; for(int i=0;i<m;i++) if(T[i][e]>1e-14){ double r=T[i][N]/T[i][e]; if(r<best-1e-15||(r<best+1e-15&&l>=0&&basis[i]<basis[l])){best=r;l=i;} }
    if(l<0) return -2;
    double pv=T[l][e]; for(int j=0;j<=N;j++) T[l][j]/=pv;
    for(int i=0;i<=m;i++) if(i!=l && T[i][e]!=0){ double f=T[i][e]; for(int j=0;j<=N;j++) T[i][j]-=f*T[l][j]; }
    basis[l]=e; }
  for(int j=0;j<n;j++) x[j]=0; for(int i=0;i<m;i++) if(basis[i]<n) x[basis[i]]=T[i][N];
  return 0;
}
/* combined bound with weights lam (sum<=1, >=0) */
static double combo_eval(const double *h, int nw, Taylor *Ts, const double *lam, double *loss){
  static __thread Taylor C; memset(&C,0,sizeof C);
  for(int j=0;j<nw;j++){ double w=lam[j]; if(w<=0) continue; C.F+=w*Ts[j].F;
    for(int k=0;k<NP;k++){ C.g[k]+=w*Ts[j].g[k]; for(int l=0;l<NP;l++){ C.H[k][l].c+=w*Ts[j].H[k][l].c; C.H[k][l].r+=w*Ts[j].H[k][l].r; } } }
  return taylor_lb(&C,h,loss);
}
static void choose_lambda(const double *h, int nw, Taylor *Ts, double *lam){
  int d=NP, m=2*d+1, n=nw+d; double A[64*80], b[64], cc[80], x[80];
  memset(A,0,sizeof(double)*m*n);
  for(int k=0;k<d;k++){ for(int j=0;j<nw;j++){ A[(2*k)*n+j]=Ts[j].g[k]*h[k]; A[(2*k+1)*n+j]=-Ts[j].g[k]*h[k]; } A[(2*k)*n+nw+k]=-1; A[(2*k+1)*n+nw+k]=-1; b[2*k]=b[2*k+1]=0; }
  for(int j=0;j<nw;j++) A[(2*d)*n+j]=1; b[2*d]=1;
  for(int j=0;j<nw;j++){ double Q=0; for(int k=0;k<d;k++) for(int l=0;l<d;l++) Q+=0.5*(fabs(Ts[j].H[k][l].c)+Ts[j].H[k][l].r)*h[k]*h[l]; cc[j]=Ts[j].F-Q-TSEARCH; }
  for(int k=0;k<d;k++) cc[nw+k]=-1;
  int st=simplex(m,n,A,b,cc,x); double s=0;
  for(int j=0;j<nw;j++){ if(!(x[j]>0)) x[j]=0; s+=x[j]; }
  if(st!=0 || s<1e-9){ int bj=0; for(int j=0;j<nw;j++) if(cc[j]>cc[bj]) bj=j; for(int j=0;j<nw;j++) lam[j]=(j==bj); return; }
  /* quantize to dyadic with sum <= 1 */
  for(int j=0;j<nw;j++){ double v=x[j]/s; lam[j]=ldexp(floor(ldexp(v,40)),-40); }
}
/* ---------- branch and bound ---------- */
typedef struct { uint8_t *buf; size_t n, cap; long leaves, nodes, excl, combo; double minL; int maxdepth; } Out;
static void put(Out *o, const void *p, size_t k){ if(o->n+k>o->cap){ o->cap=(o->cap+k)*2+1024; o->buf=realloc(o->buf,o->cap);} memcpy(o->buf+o->n,p,k); o->n+=k; }
static void put_witness(Out *o, double lam, const Witness *W){
  put(o,&lam,8); uint16_t n=W->n; put(o,&n,2);
  for(int i=0;i<W->n;i++){ int32_t v; if(W->it[i].type==0){ v=W->it[i].pt; put(o,&v,4);} else { v=-1-W->it[i].a; put(o,&v,4); v=W->it[i].m; put(o,&v,4);} }
}
static int excluded(const double *c, const double *h){
  for(int b=0;b<NB;b++){ double mx=fabs(c[PIDX[b][0]])-h[PIDX[b][0]], my=fabs(c[PIDX[b][1]])-h[PIDX[b][1]]; if(mx<0) mx=0; if(my<0) my=0;
    if(mx*mx+my*my >= TEXCL*TEXCL) return 1; }
  return 0;
}
static double ALPHA=0.7, COMBO_WIN=0.003;
static void rec(const double *c, const double *h, int depth, Out *o){
  o->nodes++; if(depth>o->maxdepth) o->maxdepth=depth;
  if(excluded(c,h)){ uint8_t t=254; put(o,&t,1); o->leaves++; o->excl++; return; }
  static __thread Witness WW[MAXW]; static __thread Taylor Ts[MAXW];
  double loss[MAXP], lossU[MAXP];
  memset(BANNED,0,nbpts); witness_at(c,&WW[0]); { Taylor T0; taylor_of(c,h,&WW[0],&T0); taylor_lb(&T0,h,lossU); }
  int v0=witness_valid(c,c,h,&WW[0]); double L=-1;
  if(v0){ taylor_of(c,h,&WW[0],&Ts[0]); L=taylor_lb(&Ts[0],h,loss); }
  if(v0 && L>TSEARCH){ uint8_t t=255; put(o,&t,1); uint8_t one=1; put(o,&one,1); put_witness(o,1.0,&WW[0]); o->leaves++; if(L<o->minL) o->minL=L; return; }
  if(L>TSEARCH-COMBO_WIN || !v0){
    int nw=0; if(v0) nw=1;
    for(int k=0;k<NP;k++) for(int sg=-1;sg<=1;sg+=2){ double c2[MAXP]; memcpy(c2,c,sizeof(double)*NP); c2[k]+=sg*ALPHA*h[k];
      if(!witness_valid(c2,c,h,&WW[nw])) continue;
      int dup=0; for(int q=0;q<nw;q++) if(WW[q].n==WW[nw].n && !memcmp(WW[q].it,WW[nw].it,sizeof(Item)*WW[nw].n)){dup=1;break;}
      if(!dup){ taylor_of(c,h,&WW[nw],&Ts[nw]); nw++; } }
    if(nw>0){ double lam[MAXW]; choose_lambda(h,nw,Ts,lam); double loss2[MAXP]; double L2=combo_eval(h,nw,Ts,lam,loss2);
      if(L2>TSEARCH){ uint8_t t=255; put(o,&t,1); uint8_t cnt=0; for(int j=0;j<nw;j++) if(lam[j]>0) cnt++; put(o,&cnt,1);
        for(int j=0;j<nw;j++) if(lam[j]>0) put_witness(o,lam[j],&WW[j]);
        o->leaves++; o->combo++; if(L2<o->minL) o->minL=L2; return; } }
  }
  if(depth>150){ fprintf(stderr,"depth exceeded\n"); exit(2); }
  int k=0; for(int i=1;i<NP;i++) if(lossU[i]>lossU[k]) k=i;
  uint8_t t=(uint8_t)k; put(o,&t,1);
  double c2[MAXP], h2[MAXP]; memcpy(c2,c,sizeof(double)*NP); memcpy(h2,h,sizeof(double)*NP);
  h2[k]=h[k]/2; c2[k]=c[k]-h2[k]; rec(c2,h2,depth+1,o); c2[k]=c[k]+h2[k]; rec(c2,h2,depth+1,o);
}
typedef struct { double c[MAXP], h[MAXP]; } Job;
static Job *jobs; static Out *outs; static int njobs, next_job; static long ndone, totnodes;
static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
static void *worker(void *arg){
  for(;;){ pthread_mutex_lock(&mu); int j=next_job++; pthread_mutex_unlock(&mu); if(j>=njobs) break;
    Out *o=&outs[j]; memset(o,0,sizeof *o); o->minL=1e9; rec(jobs[j].c,jobs[j].h,0,o);
    long dn=__sync_add_and_fetch(&ndone,1); __sync_fetch_and_add(&totnodes,o->nodes);
    if(dn%(njobs/32>0?njobs/32:1)==0) fprintf(stderr,"[%ld/%d] nodes %ld\n",dn,njobs,totnodes); }
  return NULL;
}
static int TOPL; static FILE *OF;
static void emit(int level, int j){
  if(level==TOPL){ fwrite(outs[j].buf,1,outs[j].n,OF); return; }
  uint8_t t=(uint8_t)(level%NP); fwrite(&t,1,1,OF);
  emit(level+1,j); emit(level+1,j|(1<<level));
}
int main(int argc, char **argv){
  if(argc<8){ fprintf(stderr,"usage\n"); return 1; }
  int ns[MAXB], nb=0; char *s=argv[1]; while(*s){ ns[nb++]=strtol(s,&s,10); if(*s==',') s++; }
  KG=atoi(argv[2]); TAU=atof(argv[3]); TEXCL=atof(argv[4]); TOPL=atoi(argv[5]); int nth=atoi(argv[6]);
  double margin= argc>8? atof(argv[8]): 2e-7; TSEARCH=TAU+margin;
  setup(nb,ns);
  /* domain: exact dyadic bounds; rotation upper bounds are dyadic numbers >= 2pi/n */
  for(int b=0;b<nb;b++){ DLO[PIDX[b][0]]=-TEXCL; DHI[PIDX[b][0]]=TEXCL; DLO[PIDX[b][1]]= b==0?0:-TEXCL; DHI[PIDX[b][1]]=TEXCL;
    if(PIDX[b][2]>=0){ DLO[PIDX[b][2]]=0; DHI[PIDX[b][2]]=ceil(2*M_PI/ns[b]*1024+1)/1024; } }
  njobs=1<<TOPL; jobs=calloc(njobs,sizeof(Job)); outs=calloc(njobs,sizeof(Out));
  for(int j=0;j<njobs;j++){ double lo[MAXP],hi[MAXP]; memcpy(lo,DLO,sizeof lo); memcpy(hi,DHI,sizeof hi);
    for(int l=0;l<TOPL;l++){ int k=l%NP; double mid=(lo[k]+hi[k])/2; if((j>>l)&1) lo[k]=mid; else hi[k]=mid; }
    for(int k=0;k<NP;k++){ jobs[j].c[k]=(lo[k]+hi[k])/2; jobs[j].h[k]=(hi[k]-lo[k])/2; } }
  pthread_t th[128]; pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at,256<<20);
  for(int i=0;i<nth;i++) pthread_create(&th[i],&at,worker,0); for(int i=0;i<nth;i++) pthread_join(th[i],0);
  long L=0,N=0,E=0,C=0; size_t B=0; double mL=1e9; int md=0;
  for(int j=0;j<njobs;j++){ L+=outs[j].leaves; N+=outs[j].nodes; E+=outs[j].excl; C+=outs[j].combo; B+=outs[j].n; if(outs[j].minL<mL) mL=outs[j].minL; if(outs[j].maxdepth>md) md=outs[j].maxdepth; }
  OF=fopen(argv[7],"wb"); const char magic[8]={'C','1','3','B','C','E','R','T'}; fwrite(magic,1,8,OF); emit(0,0); fclose(OF);
  printf("{\"bodies\":\"%s\",\"KG\":%d,\"MD\":%d,\"tau\":%.17g,\"texcl\":%.17g,\"nodes\":%ld,\"leaves\":%ld,\"excluded\":%ld,\"combo_leaves\":%ld,\"tree_bytes\":%zu,\"min_search_bound\":%.12f,\"maxdepth\":%d,\"domain\":[",argv[1],KG,MD,TAU,TEXCL,N,L,E,C,B,mL,md+TOPL);
  for(int k=0;k<NP;k++) printf("%s[%.17g,%.17g]",k?",":"",DLO[k],DHI[k]); printf("]}\n");
  return 0;
}
