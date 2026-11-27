// Core double-precision routines (search side; not trusted).
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#define MAXB 6
#define MAXPTS 8192
#define MD (1<<16)          /* fine disk grid */
static int NB;               /* number of moving bodies */
static int BN[MAXB];         /* polygon order of body */
static int PIDX[MAXB][3];    /* param index for x,y,phi (-1 if none) */
static int NP;               /* number of params */
static int KG = 64;          /* arc grid */
typedef struct { int body, id; double qx, qy; } BPt;   // body-frame point
static BPt bpts[MAXPTS]; static int nbpts;
static double Rn(int n){ return 1.0/(2*sin(M_PI*(n-1)/(2.0*n))); }
// point id: id<n -> corner id ; else arc j=(id-n)/(KG-1), g=(id-n)%(KG-1)+1
static void body_point(int n, int id, double *x, double *y){
  double R=Rn(n);
  if(id<n){ *x=R*cos(2*M_PI*id/n); *y=R*sin(2*M_PI*id/n); return; }
  int j=(id-n)/(KG-1), g=(id-n)%(KG-1)+1;
  double th=2*M_PI*j/n;
  double be=th+M_PI-M_PI/(2.0*n)+g*(M_PI/n)/KG;
  *x=R*cos(th)+cos(be); *y=R*sin(th)+sin(be);
}
static void setup(int nb, const int *ns){
  NB=nb; NP=0; nbpts=0;
  for(int b=0;b<nb;b++){ BN[b]=ns[b];
    PIDX[b][0]=NP++; PIDX[b][1]=NP++;
    if(b==0) PIDX[b][2]=-1; else PIDX[b][2]=NP++;
    int n=ns[b]; int tot=n+n*(KG-1);
    for(int id=0;id<tot;id++){ BPt p; p.body=b; p.id=id; body_point(n,id,&p.qx,&p.qy); bpts[nbpts++]=p; }
  }
}
static void place(const double *p, int b, double qx, double qy, double *X, double *Y){
  double tx=p[PIDX[b][0]], ty=p[PIDX[b][1]], ph = PIDX[b][2]>=0? p[PIDX[b][2]]:0.0;
  double c=cos(ph), s=sin(ph);
  *X=tx+c*qx-s*qy; *Y=ty+s*qx+c*qy;
}
/* witness: sequence of items. item type 0: moving point (index into bpts); type 1: disk run (a,b fine indices, CCW from a to b, m steps) */
typedef struct { int type; int pt; int a, m; } Item;
typedef struct { int n; Item it[2048]; } Witness;
static double cross(double ax,double ay,double bx,double by){return ax*by-ay*bx;}
typedef struct { double x,y; int idx; double ang; } HP;
static int cmpHP(const void*a,const void*b){const HP*p=a,*q=b; if(p->x!=q->x) return p->x<q->x?-1:1; if(p->y!=q->y) return p->y<q->y?-1:1; return 0;}
#define NCOARSE 1024
/* compute witness at configuration p; returns area lower bound F(p) */
static __thread unsigned char BANNED[MAXPTS];
static long NWIT=0;
static double witness_at(const double *p, Witness *W){ __sync_fetch_and_add(&NWIT,1);
  static __thread HP pts[MAXPTS+NCOARSE]; static __thread HP hull[2*(MAXPTS+NCOARSE)];
  int np=0;
  for(int i=0;i<nbpts;i++){ double X,Y; place(p,bpts[i].body,bpts[i].qx,bpts[i].qy,&X,&Y);
    if(!BANNED[i] && X*X+Y*Y>0.25*(1+1e-12)){ pts[np].x=X; pts[np].y=Y; pts[np].idx=i; np++; } }
  static HP disk_sorted[NCOARSE]; static int disk_init=0;
  if(!disk_init){ HP tmp[NCOARSE]; for(int q=0;q<NCOARSE;q++){ double a=2*M_PI*q/NCOARSE; tmp[q].x=0.5*cos(a); tmp[q].y=0.5*sin(a); tmp[q].idx=-1-q; }
    qsort(tmp,NCOARSE,sizeof(HP),cmpHP); memcpy(disk_sorted,tmp,sizeof tmp); __sync_synchronize(); disk_init=1; }
  qsort(pts,np,sizeof(HP),cmpHP);
  { static __thread HP merged[MAXPTS+NCOARSE]; int i1=0,i2=0,m=0;
    while(i1<np||i2<NCOARSE){ if(i2>=NCOARSE || (i1<np && cmpHP(&pts[i1],&disk_sorted[i2])<0)) merged[m++]=pts[i1++]; else merged[m++]=disk_sorted[i2++]; }
    memcpy(pts,merged,sizeof(HP)*m); np=m; }
  int k=0;
  for(int i=0;i<np;i++){ while(k>=2 && cross(hull[k-1].x-hull[k-2].x,hull[k-1].y-hull[k-2].y,pts[i].x-hull[k-2].x,pts[i].y-hull[k-2].y)<=0) k--; hull[k++]=pts[i]; }
  for(int i=np-2,t=k+1;i>=0;i--){ while(k>=t && cross(hull[k-1].x-hull[k-2].x,hull[k-1].y-hull[k-2].y,pts[i].x-hull[k-2].x,pts[i].y-hull[k-2].y)<=0) k--; hull[k++]=pts[i]; }
  k--; // hull[0..k-1] CCW
  // rotate so that hull starts at a moving point if any
  int start=-1; for(int i=0;i<k;i++) if(hull[i].idx>=0){start=i;break;}
  W->n=0;
  if(start<0){ // pure disk
    W->it[0].type=1; W->it[0].a=0; W->it[0].m=MD; W->n=1; return MD*sin(2*M_PI/MD)/8; }
  double F=0;
  for(int s=0;s<k;s++){
    HP *h=&hull[(start+s)%k];
    if(h->idx>=0){ Item it; it.type=0; it.pt=h->idx; W->it[W->n++]=it; }
    else {
      // disk run: find extent
      int e=s; while(e+1<k && hull[(start+e+1)%k].idx<0) e++;
      HP *prev=&hull[(start+s-1+k)%k], *next=&hull[(start+e+1)%k];
      double r1=hypot(prev->x,prev->y), r2=hypot(next->x,next->y);
      double a1=atan2(prev->y,prev->x)+acos(0.5/r1);
      double a2=atan2(next->y,next->x)-acos(0.5/r2);
      double ia=floor(a1*MD/(2*M_PI)+0.5), ib=floor(a2*MD/(2*M_PI)+0.5);
      long m=(long)(ib-ia); m%=MD; if(m<0) m+=MD;
      long a=(long)ia%MD; if(a<0) a+=MD;
      if(m>MD/2+MD/4){ /* tangents crossed: skip run (degenerate) */ }
      else { Item it; it.type=1; it.a=(int)a; it.m=(int)m; W->it[W->n++]=it; }
      s=e;
    }
  }
  return 0; // area computed by evaluator
}
/* vertex list from witness: returns count, fills coordinates; disk run contributes endpoints and run area */
static double eval_F(const double *p, const Witness *W){
  // vertices in order
  double F=0; int n=W->n;
  double vx[4096], vy[4096]; int nv=0; double runA=0;
  int isrun_after[4096];
  for(int i=0;i<n;i++){
    const Item *it=&W->it[i];
    if(it->type==0){ place(p,bpts[it->pt].body,bpts[it->pt].qx,bpts[it->pt].qy,&vx[nv],&vy[nv]); isrun_after[nv]=0; nv++; }
    else { double a=2*M_PI*it->a/MD, b=2*M_PI*(it->a+it->m)/MD;
      vx[nv]=0.5*cos(a); vy[nv]=0.5*sin(a); isrun_after[nv]=1; nv++;
      vx[nv]=0.5*cos(b); vy[nv]=0.5*sin(b); isrun_after[nv]=0; nv++;
      runA += it->m*sin(2*M_PI/MD)/8; }
  }
  for(int i=0;i<nv;i++){ int j=(i+1)%nv; if(isrun_after[i]) continue; F+=0.5*cross(vx[i],vy[i],vx[j],vy[j]); }
  return F+runA;
}
static double area_lb(const double *p){ Witness W; witness_at(p,&W); return eval_F(p,&W); }
