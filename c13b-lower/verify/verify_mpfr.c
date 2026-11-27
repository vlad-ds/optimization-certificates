/*
 * Verifier B for the C13b lower-bound certificate: endpoint interval arithmetic on top of
 * GNU MPFR with directed rounding (every lower endpoint rounded down, every upper endpoint
 * rounded up).  Written independently of verifier A; shares no code with it.
 *
 * usage: verify_mpfr HEADER.json CERT.bin [NTHREADS] [TAU_OVERRIDE]
 * exit 0 iff every check passes.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <gmp.h>
#include <mpfr.h>

#define PR 160
#define MAXNP 16
#define MAXBODY 6
#define MAXV 2200

typedef struct { mpfr_t lo, hi; } I;
static void Iinit(I *a){ mpfr_init2(a->lo,PR); mpfr_init2(a->hi,PR); mpfr_set_zero(a->lo,1); mpfr_set_zero(a->hi,1); }
static void Iclear(I *a){ mpfr_clear(a->lo); mpfr_clear(a->hi); }
static void Iset(I *r, const I *a){ mpfr_set(r->lo,a->lo,MPFR_RNDD); mpfr_set(r->hi,a->hi,MPFR_RNDU); }
static void Isetsi(I *r, long v){ mpfr_set_si(r->lo,v,MPFR_RNDD); mpfr_set_si(r->hi,v,MPFR_RNDU); }
static void Isetd(I *r, double v){ mpfr_set_d(r->lo,v,MPFR_RNDD); mpfr_set_d(r->hi,v,MPFR_RNDU); }
static void Isetq(I *r, const mpq_t q){ mpfr_set_q(r->lo,q,MPFR_RNDD); mpfr_set_q(r->hi,q,MPFR_RNDU); }
static void Iadd(I *r, const I *a, const I *b){ mpfr_add(r->lo,a->lo,b->lo,MPFR_RNDD); mpfr_add(r->hi,a->hi,b->hi,MPFR_RNDU); }
static void Isub(I *r, const I *a, const I *b){ mpfr_t t; mpfr_init2(t,PR); mpfr_sub(t,a->lo,b->hi,MPFR_RNDD); mpfr_sub(r->hi,a->hi,b->lo,MPFR_RNDU); mpfr_set(r->lo,t,MPFR_RNDD); mpfr_clear(t); }
static void Ineg(I *r, const I *a){ mpfr_t t; mpfr_init2(t,PR); mpfr_neg(t,a->hi,MPFR_RNDD); mpfr_neg(r->hi,a->lo,MPFR_RNDU); mpfr_set(r->lo,t,MPFR_RNDD); mpfr_clear(t); }
static void Imul(I *r, const I *a, const I *b){
  mpfr_t p[4], q[4]; for(int i=0;i<4;i++){ mpfr_init2(p[i],PR); mpfr_init2(q[i],PR); }
  mpfr_mul(p[0],a->lo,b->lo,MPFR_RNDD); mpfr_mul(p[1],a->lo,b->hi,MPFR_RNDD); mpfr_mul(p[2],a->hi,b->lo,MPFR_RNDD); mpfr_mul(p[3],a->hi,b->hi,MPFR_RNDD);
  mpfr_mul(q[0],a->lo,b->lo,MPFR_RNDU); mpfr_mul(q[1],a->lo,b->hi,MPFR_RNDU); mpfr_mul(q[2],a->hi,b->lo,MPFR_RNDU); mpfr_mul(q[3],a->hi,b->hi,MPFR_RNDU);
  mpfr_min(p[0],p[0],p[1],MPFR_RNDD); mpfr_min(p[2],p[2],p[3],MPFR_RNDD); mpfr_min(p[0],p[0],p[2],MPFR_RNDD);
  mpfr_max(q[0],q[0],q[1],MPFR_RNDU); mpfr_max(q[2],q[2],q[3],MPFR_RNDU); mpfr_max(q[0],q[0],q[2],MPFR_RNDU);
  mpfr_set(r->lo,p[0],MPFR_RNDD); mpfr_set(r->hi,q[0],MPFR_RNDU);
  for(int i=0;i<4;i++){ mpfr_clear(p[i]); mpfr_clear(q[i]); }
}
static void Imuld(I *r, const I *a, double d){ I t; Iinit(&t); Isetd(&t,d); Imul(r,a,&t); Iclear(&t); }
/* division by an interval that is certainly positive */
static int Idivpos(I *r, const I *a, const I *b){
  if(mpfr_sgn(b->lo)<=0) return 0;
  mpfr_t p[4], q[4]; for(int i=0;i<4;i++){ mpfr_init2(p[i],PR); mpfr_init2(q[i],PR); }
  mpfr_div(p[0],a->lo,b->lo,MPFR_RNDD); mpfr_div(p[1],a->lo,b->hi,MPFR_RNDD); mpfr_div(p[2],a->hi,b->lo,MPFR_RNDD); mpfr_div(p[3],a->hi,b->hi,MPFR_RNDD);
  mpfr_div(q[0],a->lo,b->lo,MPFR_RNDU); mpfr_div(q[1],a->lo,b->hi,MPFR_RNDU); mpfr_div(q[2],a->hi,b->lo,MPFR_RNDU); mpfr_div(q[3],a->hi,b->hi,MPFR_RNDU);
  mpfr_min(p[0],p[0],p[1],MPFR_RNDD); mpfr_min(p[2],p[2],p[3],MPFR_RNDD); mpfr_min(p[0],p[0],p[2],MPFR_RNDD);
  mpfr_max(q[0],q[0],q[1],MPFR_RNDU); mpfr_max(q[2],q[2],q[3],MPFR_RNDU); mpfr_max(q[0],q[0],q[2],MPFR_RNDU);
  mpfr_set(r->lo,p[0],MPFR_RNDD); mpfr_set(r->hi,q[0],MPFR_RNDU);
  for(int i=0;i<4;i++){ mpfr_clear(p[i]); mpfr_clear(q[i]); }
  return 1;
}
/* sqrt of a nonnegative quantity (lower end clamped at 0, which is valid when the true value is >= 0) */
static void Isqrt(I *r, const I *a){
  if(mpfr_sgn(a->lo)<0) mpfr_set_zero(r->lo,1); else mpfr_sqrt(r->lo,a->lo,MPFR_RNDD);
  if(mpfr_sgn(a->hi)<0) mpfr_set_zero(r->hi,1); else mpfr_sqrt(r->hi,a->hi,MPFR_RNDU);
}
static void Iabs(I *r, const I *a){
  if(mpfr_sgn(a->lo)>=0){ Iset(r,a); return; }
  if(mpfr_sgn(a->hi)<=0){ Ineg(r,a); return; }
  mpfr_t t; mpfr_init2(t,PR); mpfr_neg(t,a->lo,MPFR_RNDU); mpfr_max(r->hi,t,a->hi,MPFR_RNDU); mpfr_set_zero(r->lo,1); mpfr_clear(t);
}
/* cos/sin via 1-Lipschitz enclosure around the (exact) midpoint */
static void Itrig(I *rc, I *rs, const I *a){
  mpfr_t m, w, t; mpfr_init2(m,PR+8); mpfr_init2(w,PR); mpfr_init2(t,PR);
  mpfr_add(m,a->lo,a->hi,MPFR_RNDN); mpfr_div_2ui(m,m,1,MPFR_RNDN);
  mpfr_sub(w,a->hi,m,MPFR_RNDU); mpfr_sub(t,m,a->lo,MPFR_RNDU); mpfr_max(w,w,t,MPFR_RNDU);
  if(rc){ mpfr_cos(rc->lo,m,MPFR_RNDD); mpfr_sub(rc->lo,rc->lo,w,MPFR_RNDD); mpfr_cos(rc->hi,m,MPFR_RNDU); mpfr_add(rc->hi,rc->hi,w,MPFR_RNDU); }
  if(rs){ mpfr_sin(rs->lo,m,MPFR_RNDD); mpfr_sub(rs->lo,rs->lo,w,MPFR_RNDD); mpfr_sin(rs->hi,m,MPFR_RNDU); mpfr_add(rs->hi,rs->hi,w,MPFR_RNDU); }
  mpfr_clear(m); mpfr_clear(w); mpfr_clear(t);
}
static I PI;
static int Ipos(const I *a){ return mpfr_sgn(a->lo)>0; }
static int Ilt(const I *a, const I *b){ return mpfr_less_p(a->hi,b->lo); }       /* a < b certainly */
static int Ige(const I *a, const I *b){ return mpfr_greaterequal_p(a->lo,b->hi); } /* a >= b certainly */

/* ------------------------------------------------------------------ header */
static int NBOD, BOD[MAXBODY], KG, MD, NP, PK[MAXBODY][3];
static mpq_t TAUQ, TQ, DLO[MAXNP], DHI[MAXNP];
static char *slurp(const char *p, size_t *n){ FILE *f=fopen(p,"rb"); if(!f) return 0; fseek(f,0,SEEK_END); long L=ftell(f); fseek(f,0,SEEK_SET); char *b=malloc(L+1); if(fread(b,1,L,f)!=(size_t)L){fclose(f);return 0;} b[L]=0; fclose(f); if(n)*n=L; return b; }
static const char *jkey(const char *s, const char *k){ char pat[64]; snprintf(pat,sizeof pat,"\"%s\"",k); const char *p=strstr(s,pat); if(!p) return 0; p+=strlen(pat); while(*p==' '||*p==':'||*p=='\n'||*p=='\t') p++; return p; }
static int jfrac(const char *p, mpq_t q){ /* parses "a/b" or "a" in quotes */
  if(*p!='"') return 0; p++; char buf[256]; int i=0; while(*p && *p!='"' && i<255) buf[i++]=*p++; buf[i]=0;
  if(mpq_set_str(q,buf,10)!=0) return 0; mpq_canonicalize(q); return 1; }
static int read_header(const char *path){
  char *s=slurp(path,0); if(!s) return 0;
  const char *p=jkey(s,"bodies"); if(!p||*p!='[') return 0; p++; NBOD=0;
  while(*p && *p!=']'){ if(*p>='0'&&*p<='9'){ BOD[NBOD++]=strtol(p,(char**)&p,10); } else p++; }
  p=jkey(s,"KG"); if(!p) return 0; KG=atoi(p);
  p=jkey(s,"MD"); if(!p) return 0; MD=atoi(p);
  mpq_init(TAUQ); mpq_init(TQ);
  p=jkey(s,"tau"); if(!p||!jfrac(p,TAUQ)) return 0;
  p=jkey(s,"texcl"); if(!p||!jfrac(p,TQ)) return 0;
  NP=0; for(int b=0;b<NBOD;b++){ PK[b][0]=NP++; PK[b][1]=NP++; PK[b][2]= b==0? -1: NP++; }
  p=jkey(s,"domain"); if(!p||*p!='[') return 0; p++;
  for(int k=0;k<NP;k++){ mpq_init(DLO[k]); mpq_init(DHI[k]);
    while(*p && *p!='[') p++; if(!*p) return 0; p++; while(*p==' '||*p=='\n'||*p=='\r'||*p=='\t') p++;
    if(!jfrac(p,DLO[k])) return 0; p++; while(*p && *p!='"') p++; p++; while(*p==' '||*p==','||*p=='\n'||*p=='\r'||*p=='\t') p++;
    if(!jfrac(p,DHI[k])) return 0; p++; while(*p && *p!=']') p++; p++; }
  free(s); return 1;
}
/* ------------------------------------------------------------------ geometry constants */
static int NPTS, OFF[MAXBODY];
static I *QX, *QY, *QN; static int *QB;
static I *DX, *DY;      /* disc grid points */
static I RUNSTEP;       /* sin(2 pi / MD) / 8 */
static void vertex_of(int n, int k, I *x, I *y){   /* R_n (cos 2pi k/n, sin 2pi k/n), R_n = 1/(2 cos(pi/2n)) */
  I a, c, R, two; Iinit(&a); Iinit(&c); Iinit(&R); Iinit(&two);
  Imuld(&a,&PI,1.0); { I t; Iinit(&t); Isetsi(&t,2*n); Idivpos(&a,&PI,&t); Iclear(&t); }
  Itrig(&c,0,&a); Isetsi(&two,2); Imul(&c,&c,&two); { I one; Iinit(&one); Isetsi(&one,1); Idivpos(&R,&one,&c); Iclear(&one); }
  { I t, d; Iinit(&t); Iinit(&d); Isetsi(&t,2*k); Imul(&t,&t,&PI); Isetsi(&d,n); Idivpos(&t,&t,&d); Itrig(x,y,&t); Imul(x,x,&R); Imul(y,y,&R); Iclear(&t); Iclear(&d); }
  Iclear(&a); Iclear(&c); Iclear(&R); Iclear(&two);
}
static void setup_constants(void){
  Iinit(&PI); mpfr_const_pi(PI.lo,MPFR_RNDD); mpfr_const_pi(PI.hi,MPFR_RNDU);
  NPTS=0; for(int b=0;b<NBOD;b++){ OFF[b]=NPTS; NPTS+=BOD[b]*KG; }
  QX=malloc(sizeof(I)*NPTS); QY=malloc(sizeof(I)*NPTS); QN=malloc(sizeof(I)*NPTS); QB=malloc(sizeof(int)*NPTS);
  for(int b=0;b<NBOD;b++){ int n=BOD[b];
    for(int id=0;id<n*KG;id++){ int g=OFF[b]+id; Iinit(&QX[g]); Iinit(&QY[g]); Iinit(&QN[g]); QB[g]=b;
      if(id<n) vertex_of(n,id,&QX[g],&QY[g]);
      else { int j=(id-n)/(KG-1), gg=(id-n)%(KG-1)+1; I vx,vy,be,t,d,c,s; Iinit(&vx);Iinit(&vy);Iinit(&be);Iinit(&t);Iinit(&d);Iinit(&c);Iinit(&s);
        vertex_of(n,j,&vx,&vy);
        /* beta = pi * ( 2 j KG*2 + 2n KG - KG + 2 gg ) / (2 n KG) */
        long num = 4L*j*KG + 2L*n*KG - KG + 2L*gg; long den = 2L*n*KG;
        Isetsi(&t,num); Imul(&t,&t,&PI); Isetsi(&d,den); Idivpos(&be,&t,&d);
        Itrig(&c,&s,&be); Iadd(&QX[g],&vx,&c); Iadd(&QY[g],&vy,&s);
        Iclear(&vx);Iclear(&vy);Iclear(&be);Iclear(&t);Iclear(&d);Iclear(&c);Iclear(&s); }
      I a,b2; Iinit(&a); Iinit(&b2); Imul(&a,&QX[g],&QX[g]); Imul(&b2,&QY[g],&QY[g]); Iadd(&a,&a,&b2); Isqrt(&QN[g],&a); Iclear(&a); Iclear(&b2); } }
  DX=malloc(sizeof(I)*MD); DY=malloc(sizeof(I)*MD);
  for(int a=0;a<MD;a++){ I t,d; Iinit(&t); Iinit(&d); Iinit(&DX[a]); Iinit(&DY[a]); Isetsi(&t,2L*a); Imul(&t,&t,&PI); Isetsi(&d,MD); Idivpos(&t,&t,&d);
    Itrig(&DX[a],&DY[a],&t); mpfr_div_2ui(DX[a].lo,DX[a].lo,1,MPFR_RNDD); mpfr_div_2ui(DX[a].hi,DX[a].hi,1,MPFR_RNDU);
    mpfr_div_2ui(DY[a].lo,DY[a].lo,1,MPFR_RNDD); mpfr_div_2ui(DY[a].hi,DY[a].hi,1,MPFR_RNDU); Iclear(&t); Iclear(&d); }
  Iinit(&RUNSTEP); { I t,d; Iinit(&t); Iinit(&d); Isetsi(&t,2); Imul(&t,&t,&PI); Isetsi(&d,MD); Idivpos(&t,&t,&d); Itrig(0,&RUNSTEP,&t);
    mpfr_div_2ui(RUNSTEP.lo,RUNSTEP.lo,3,MPFR_RNDD); mpfr_div_2ui(RUNSTEP.hi,RUNSTEP.hi,3,MPFR_RNDU); Iclear(&t); Iclear(&d); }
}
/* global lemma checks */
static int global_checks(void){
  int ok=1;
  for(int b=0;b<NBOD;b++){ if(BOD[b]<3 || BOD[b]%2==0){ ok=0; printf("header fail: body order must be odd >= 3\n"); } for(int c=0;c<b;c++) if(BOD[c]==BOD[b]){ ok=0; printf("header fail: repeated body\n"); } }
  if(KG<1 || MD<8){ ok=0; printf("header fail: KG/MD\n"); } I one; Iinit(&one); Isetsi(&one,1);
  for(int b=0;b<NBOD;b++){ int n=BOD[b]; int cnt=0;
    I *Vx=malloc(sizeof(I)*n), *Vy=malloc(sizeof(I)*n); for(int k=0;k<n;k++){ Iinit(&Vx[k]); Iinit(&Vy[k]); vertex_of(n,k,&Vx[k],&Vy[k]); }
    for(int id=n; id<n*KG; id++){ int j=(id-n)/(KG-1); int g=OFF[b]+id;
      for(int k=0;k<n;k++){ if(k==j) continue; I dx,dy,s; Iinit(&dx);Iinit(&dy);Iinit(&s);
        Isub(&dx,&QX[g],&Vx[k]); Isub(&dy,&QY[g],&Vy[k]); Imul(&dx,&dx,&dx); Imul(&dy,&dy,&dy); Iadd(&s,&dx,&dy);
        if(!Ilt(&s,&one)){ ok=0; fprintf(stderr,"membership fail n=%d id=%d k=%d\n",n,id,k); }
        Iclear(&dx);Iclear(&dy);Iclear(&s); }
      cnt++; }
    printf("  B_%d: %d arc grid points certified inside every unit disc about a vertex\n",n,cnt);
    for(int k=0;k<n;k++){ Iclear(&Vx[k]); Iclear(&Vy[k]); } free(Vx); free(Vy); }
  /* domain */
  mpq_t mT; mpq_init(mT); mpq_neg(mT,TQ); mpq_t z; mpq_init(z);
  for(int b=0;b<NBOD;b++){
    if(!mpq_equal(DLO[PK[b][0]],mT)||!mpq_equal(DHI[PK[b][0]],TQ)) { ok=0; printf("domain x fail\n"); }
    if(!mpq_equal(DLO[PK[b][1]], b==0? z: mT)||!mpq_equal(DHI[PK[b][1]],TQ)) { ok=0; printf("domain y fail\n"); }
    if(PK[b][2]>=0){ I up, tw; Iinit(&up); Iinit(&tw); Isetq(&up,DHI[PK[b][2]]); Isetsi(&tw,2); Imul(&tw,&tw,&PI); { I d; Iinit(&d); Isetsi(&d,BOD[b]); Idivpos(&tw,&tw,&d); Iclear(&d); }
      if(mpq_sgn(DLO[PK[b][2]])!=0 || !Ige(&up,&tw)){ ok=0; printf("domain phi fail\n"); } Iclear(&up); Iclear(&tw); } }
  /* exclusion lemma: f(d) = (pi - acos(1/(2d)))/4 + sqrt(d^2-1/4)/2 > tau, d^2 = T^2+R^2+2RT cos(pi/n) */
  for(int b=0;b<NBOD;b++){ int n=BOD[b]; I T,R,c,d2,t,d,f,u,tau; Iinit(&T);Iinit(&R);Iinit(&c);Iinit(&d2);Iinit(&t);Iinit(&d);Iinit(&f);Iinit(&u);Iinit(&tau);
    Isetq(&T,TQ); Isetq(&tau,TAUQ);
    { I a,k; Iinit(&a); Iinit(&k); Isetsi(&k,2*n); Idivpos(&a,&PI,&k); Itrig(&c,0,&a); Isetsi(&k,2); Imul(&c,&c,&k); Idivpos(&R,&one,&c); Isetsi(&k,n); Idivpos(&a,&PI,&k); Itrig(&c,0,&a); Iclear(&a); Iclear(&k); }
    Imul(&d2,&T,&T); Imul(&t,&R,&R); Iadd(&d2,&d2,&t); Imul(&t,&R,&T); Imul(&t,&t,&c); Imuld(&t,&t,2.0); Iadd(&d2,&d2,&t); Isqrt(&d,&d2);
    /* acos(1/(2d)) : decreasing in its argument */
    Imuld(&t,&d,2.0); Idivpos(&u,&one,&t);
    I ac; Iinit(&ac); mpfr_acos(ac.lo,u.hi,MPFR_RNDD); mpfr_acos(ac.hi,u.lo,MPFR_RNDU);
    Isub(&f,&PI,&ac); Imuld(&f,&f,0.25); { I q,s; Iinit(&q); Iinit(&s); Isetd(&q,0.25); Isub(&q,&d2,&q); Isqrt(&s,&q); Imuld(&s,&s,0.5); Iadd(&f,&f,&s); Iclear(&q); Iclear(&s); }
    if(!Ilt(&tau,&f)){ ok=0; printf("exclusion lemma fail n=%d\n",n); }
    else mpfr_printf("  exclusion lemma n=%d: f(d_n(T)) >= %.12Rf > tau\n",n,f.lo);
    Iclear(&T);Iclear(&R);Iclear(&c);Iclear(&d2);Iclear(&t);Iclear(&d);Iclear(&f);Iclear(&u);Iclear(&tau);Iclear(&ac); }
  mpq_clear(mT); mpq_clear(z); Iclear(&one);
  return ok;
}
/* ------------------------------------------------------------------ tree */
typedef struct { uint8_t kind; uint64_t pos; uint32_t i[MAXNP]; uint8_t l[MAXNP]; } Leaf;
static uint8_t *BUF; static size_t BLEN;
static Leaf *LV; static long NLV, CAPLV;
static long payload_len(size_t pos, int *bad){
  size_t p=pos; if(p>=BLEN){*bad=1;return 0;} int nw=BUF[p++];
  for(int w=0;w<nw;w++){ if(p+10>BLEN){*bad=1;return 0;} p+=8; uint16_t n; memcpy(&n,BUF+p,2); p+=2;
    for(int k=0;k<n;k++){ if(p+4>BLEN){*bad=1;return 0;} int32_t v; memcpy(&v,BUF+p,4); p+=4; if(v<0){ if(p+4>BLEN){*bad=1;return 0;} p+=4; } } }
  return (long)(p-pos);
}
static int walk(void){
  if(BLEN<8 || memcmp(BUF,"C13BCERT",8)) return 0;
  size_t pos=8; typedef struct { uint32_t i[MAXNP]; uint8_t l[MAXNP]; } Box;
  long cap=1024, sp=0; Box *st=malloc(sizeof(Box)*cap); memset(&st[0],0,sizeof(Box)); sp=1;
  while(sp>0){ Box bx=st[--sp]; if(pos>=BLEN) return 0; uint8_t t=BUF[pos++];
    if(t<NP){ if(bx.l[t]>=31) return 0; Box lo=bx, hi=bx; lo.i[t]=2*bx.i[t]; hi.i[t]=2*bx.i[t]+1; lo.l[t]=hi.l[t]=bx.l[t]+1;
      if(sp+2>cap){ cap*=2; st=realloc(st,sizeof(Box)*cap);} st[sp++]=hi; st[sp++]=lo; }
    else if(t==254||t==255){ if(NLV>=CAPLV){ CAPLV=CAPLV?2*CAPLV:1<<16; LV=realloc(LV,sizeof(Leaf)*CAPLV);} Leaf *L=&LV[NLV++]; L->kind=t; L->pos=pos; memcpy(L->i,bx.i,sizeof bx.i); memcpy(L->l,bx.l,sizeof bx.l);
      if(t==255){ int bad=0; long n=payload_len(pos,&bad); if(bad) return 0; pos+=n; } }
    else return 0; }
  free(st);
  return pos==BLEN;
}
/* exact box: centre and half-width as mpq */
static void box_q(const Leaf *L, mpq_t *c, mpq_t *h){
  mpq_t w; mpq_init(w);
  for(int k=0;k<NP;k++){ mpq_sub(w,DHI[k],DLO[k]); mpz_mul_2exp(mpq_denref(w),mpq_denref(w),L->l[k]+1); mpq_canonicalize(w); /* w = half width */
    mpq_set(h[k],w); mpq_set_ui(c[k],2*L->i[k]+1,1); mpq_mul(c[k],c[k],w); mpq_add(c[k],c[k],DLO[k]); }
  mpq_clear(w);
}
static int check_excl(const Leaf *L){
  mpq_t c[MAXNP], h[MAXNP], mx, my, s, T2; for(int k=0;k<NP;k++){ mpq_init(c[k]); mpq_init(h[k]); } mpq_init(mx); mpq_init(my); mpq_init(s); mpq_init(T2);
  box_q(L,c,h); mpq_mul(T2,TQ,TQ); int ok=0;
  for(int b=0;b<NBOD && !ok;b++){ int kx=PK[b][0], ky=PK[b][1];
    mpq_abs(mx,c[kx]); mpq_sub(mx,mx,h[kx]); if(mpq_sgn(mx)<0) mpq_set_ui(mx,0,1);
    mpq_abs(my,c[ky]); mpq_sub(my,my,h[ky]); if(mpq_sgn(my)<0) mpq_set_ui(my,0,1);
    mpq_mul(mx,mx,mx); mpq_mul(my,my,my); mpq_add(s,mx,my); if(mpq_cmp(s,T2)>=0) ok=1; }
  for(int k=0;k<NP;k++){ mpq_clear(c[k]); mpq_clear(h[k]); } mpq_clear(mx); mpq_clear(my); mpq_clear(s); mpq_clear(T2);
  return ok;
}
/* vector "ball": centre (x,y) intervals, radius r (interval enclosing the radius bound) */
typedef struct { I x,y,r; } VB;
static void VBinit(VB *v){ Iinit(&v->x); Iinit(&v->y); Iinit(&v->r); }
static void VBclear(VB *v){ Iclear(&v->x); Iclear(&v->y); Iclear(&v->r); }
/* cross of balls: c = ux vy - uy vx ; r = |u| vr + |v| ur + ur vr */
static void bcross(I *c, I *r, const VB *u, const VB *v){
  I a,b,nu,nv; Iinit(&a);Iinit(&b);Iinit(&nu);Iinit(&nv);
  Imul(&a,&u->x,&v->y); Imul(&b,&u->y,&v->x); Isub(c,&a,&b);
  Imul(&a,&u->x,&u->x); Imul(&b,&u->y,&u->y); Iadd(&a,&a,&b); Isqrt(&nu,&a);
  Imul(&a,&v->x,&v->x); Imul(&b,&v->y,&v->y); Iadd(&a,&a,&b); Isqrt(&nv,&a);
  Imul(&a,&nu,&v->r); Imul(&b,&nv,&u->r); Iadd(r,&a,&b); Imul(&a,&u->r,&v->r); Iadd(r,r,&a);
  Iclear(&a);Iclear(&b);Iclear(&nu);Iclear(&nv);
}
typedef struct { int body; int pt; VB X; VB D[3]; VB DD; int nd; } Vx;
typedef struct { I F, g[MAXNP], Hc[MAXNP][MAXNP], Hr[MAXNP][MAXNP]; } Tay;
static void Tinit(Tay *T){ Iinit(&T->F); for(int k=0;k<MAXNP;k++){ Iinit(&T->g[k]); for(int l=0;l<MAXNP;l++){ Iinit(&T->Hc[k][l]); Iinit(&T->Hr[k][l]); } } }
static void Tclear(Tay *T){ Iclear(&T->F); for(int k=0;k<MAXNP;k++){ Iclear(&T->g[k]); for(int l=0;l<MAXNP;l++){ Iclear(&T->Hc[k][l]); Iclear(&T->Hr[k][l]); } } }
static void Hadd(Tay *T, int k, int l, const I *c, const I *r){ /* adds c/2, r/2 */
  I hc, hr; Iinit(&hc); Iinit(&hr); Imuld(&hc,c,0.5); Imuld(&hr,r,0.5);
  Iadd(&T->Hc[k][l],&T->Hc[k][l],&hc); Iadd(&T->Hr[k][l],&T->Hr[k][l],&hr);
  if(k!=l){ Iadd(&T->Hc[l][k],&T->Hc[l][k],&hc); Iadd(&T->Hr[l][k],&T->Hr[l][k],&hr); }
  Iclear(&hc); Iclear(&hr);
}
typedef struct { I tx,ty,co,si,hxy,hp; int kp; } BodyC;
/* returns 1 ok, 0 failed; accumulates into T */
static int witness(const uint8_t *p, size_t *adv, BodyC *bc, Tay *T, double *lam){
  size_t q=0; memcpy(lam,p+q,8); q+=8; uint16_t n; memcpy(&n,p+q,2); q+=2;
  static __thread Vx *V=0; static __thread int vcap=0;
  int nv=0; long runs=0, nobt=0; int isrun[MAXV]; int ok=1;
  if(!V){ vcap=MAXV; V=malloc(sizeof(Vx)*vcap); for(int i=0;i<vcap;i++){ VBinit(&V[i].X); for(int d=0;d<3;d++) VBinit(&V[i].D[d]); VBinit(&V[i].DD); } }
  for(int k=0;k<n;k++){ int32_t v; memcpy(&v,p+q,4); q+=4;
    if(nv+2>=MAXV){ ok=0; break; }
    if(v>=0){ if(v>=NPTS){ ok=0; continue; } int b=QB[v]; BodyC *B=&bc[b]; Vx *X=&V[nv];
      X->body=b; X->pt=v; I rx,ry,t; Iinit(&rx);Iinit(&ry);Iinit(&t);
      Imul(&rx,&B->co,&QX[v]); Imul(&t,&B->si,&QY[v]); Isub(&rx,&rx,&t);
      Imul(&ry,&B->si,&QX[v]); Imul(&t,&B->co,&QY[v]); Iadd(&ry,&ry,&t);
      Iadd(&X->X.x,&B->tx,&rx); Iadd(&X->X.y,&B->ty,&ry); Imul(&t,&QN[v],&B->hp); Iadd(&X->X.r,&B->hxy,&t);
      Isetsi(&X->D[0].x,1); Isetsi(&X->D[0].y,0); Isetsi(&X->D[0].r,0);
      Isetsi(&X->D[1].x,0); Isetsi(&X->D[1].y,1); Isetsi(&X->D[1].r,0);
      X->nd=2;
      if(B->kp>=0){ X->nd=3; Ineg(&X->D[2].x,&ry); Iset(&X->D[2].y,&rx); Iset(&X->D[2].r,&t); Ineg(&X->DD.x,&rx); Ineg(&X->DD.y,&ry); Iset(&X->DD.r,&t); }
      Iclear(&rx);Iclear(&ry);Iclear(&t); isrun[nv]=0; nv++; }
    else { int a=-1-v; int32_t m; memcpy(&m,p+q,4); q+=4; if(a<0||a>=MD||m<0||m>=MD){ ok=0; continue; }
      int bb=(a+m)%MD; Vx *X=&V[nv]; X->body=-1; X->nd=0; Iset(&X->X.x,&DX[a]); Iset(&X->X.y,&DY[a]); Isetsi(&X->X.r,0); isrun[nv]=1; nv++;
      X=&V[nv]; X->body=-1; X->nd=0; Iset(&X->X.x,&DX[bb]); Iset(&X->X.y,&DY[bb]); Isetsi(&X->X.r,0); isrun[nv]=0; nv++; runs+=m; } }
  *adv=q;
  if(!ok || nv<3) return 0;
  I S, c, r, d, a, b, t, u; Iinit(&S);Iinit(&c);Iinit(&r);Iinit(&d);Iinit(&a);Iinit(&b);Iinit(&t);Iinit(&u);
  for(int i=0;i<nv && ok;i++){ if(isrun[i]) continue; Vx *U=&V[i], *W=&V[(i+1)%nv];
    /* centre cross and dot; angle bookkeeping */
    Imul(&a,&U->X.x,&W->X.y); Imul(&b,&U->X.y,&W->X.x); Isub(&c,&a,&b);
    Imul(&a,&U->X.x,&W->X.x); Imul(&b,&U->X.y,&W->X.y); Iadd(&d,&a,&b);
    if(!Ipos(&c)){ ok=0; break; }
    if(Ipos(&d)){ /* acute: theta <= (pi/2) sin theta */
      Imul(&a,&U->X.x,&U->X.x); Imul(&b,&U->X.y,&U->X.y); Iadd(&a,&a,&b); Isqrt(&t,&a);
      Imul(&a,&W->X.x,&W->X.x); Imul(&b,&W->X.y,&W->X.y); Iadd(&a,&a,&b); Isqrt(&u,&a); Imul(&t,&t,&u);
      if(!Idivpos(&a,&c,&t)){ ok=0; break; } Iadd(&S,&S,&a); }
    else nobt++;   /* positive cross product: theta < pi */
    if(U->body>=0 && U->body==W->body){
      BodyC *B=&bc[U->body]; int kx=PK[U->body][0], ky=PK[U->body][1], kp=PK[U->body][2];
      I wx,wy,wn,rx,ry,axb; Iinit(&wx);Iinit(&wy);Iinit(&wn);Iinit(&rx);Iinit(&ry);Iinit(&axb);
      Isub(&wx,&QX[W->pt],&QX[U->pt]); Isub(&wy,&QY[W->pt],&QY[U->pt]);
      Imul(&a,&wx,&wx); Imul(&b,&wy,&wy); Iadd(&a,&a,&b); Isqrt(&wn,&a);
      Imul(&rx,&B->co,&wx); Imul(&a,&B->si,&wy); Isub(&rx,&rx,&a);
      Imul(&ry,&B->si,&wx); Imul(&a,&B->co,&wy); Iadd(&ry,&ry,&a);
      Imul(&a,&QX[U->pt],&QY[W->pt]); Imul(&b,&QY[U->pt],&QX[W->pt]); Isub(&axb,&a,&b);
      /* F += (axb + tx ry - ty rx)/2 */
      Imul(&a,&B->tx,&ry); Imul(&b,&B->ty,&rx); Isub(&a,&a,&b); Iadd(&a,&a,&axb); Imuld(&a,&a,0.5); Iadd(&T->F,&T->F,&a);
      VB tB, RwB; VBinit(&tB); VBinit(&RwB); Iset(&tB.x,&B->tx); Iset(&tB.y,&B->ty); Iset(&tB.r,&B->hxy);
      Iset(&RwB.x,&rx); Iset(&RwB.y,&ry); Imul(&RwB.r,&wn,&B->hp);
      I c1,r1; Iinit(&c1); Iinit(&r1); bcross(&c1,&r1,&tB,&RwB);
      Iadd(&a,&axb,&c1); Isub(&a,&a,&r1); if(!Ipos(&a)) ok=0;
      Imuld(&a,&ry,0.5); Iadd(&T->g[kx],&T->g[kx],&a); Imuld(&a,&rx,0.5); Isub(&T->g[ky],&T->g[ky],&a);
      if(kp>=0){ Imul(&a,&B->tx,&rx); Imul(&b,&B->ty,&ry); Iadd(&a,&a,&b); Imuld(&a,&a,0.5); Iadd(&T->g[kp],&T->g[kp],&a);
        Hadd(T,kx,kp,&rx,&RwB.r); Hadd(T,ky,kp,&ry,&RwB.r); Ineg(&a,&c1); Hadd(T,kp,kp,&a,&r1); }
      Iclear(&c1); Iclear(&r1); VBclear(&tB); VBclear(&RwB);
      Iclear(&wx);Iclear(&wy);Iclear(&wn);Iclear(&rx);Iclear(&ry);Iclear(&axb);
    } else {
      Imuld(&a,&c,0.5); Iadd(&T->F,&T->F,&a);
      I c1,r1; Iinit(&c1); Iinit(&r1); bcross(&c1,&r1,&U->X,&W->X); Isub(&a,&c1,&r1); if(!Ipos(&a)) ok=0;
      if(U->body>=0) for(int s=0;s<U->nd;s++){ Imul(&a,&U->D[s].x,&W->X.y); Imul(&b,&U->D[s].y,&W->X.x); Isub(&a,&a,&b); Imuld(&a,&a,0.5); int k=PK[U->body][s]; Iadd(&T->g[k],&T->g[k],&a); }
      if(W->body>=0) for(int s=0;s<W->nd;s++){ Imul(&a,&U->X.x,&W->D[s].y); Imul(&b,&U->X.y,&W->D[s].x); Isub(&a,&a,&b); Imuld(&a,&a,0.5); int k=PK[W->body][s]; Iadd(&T->g[k],&T->g[k],&a); }
      if(U->body>=0 && U->nd==3){ bcross(&c1,&r1,&U->DD,&W->X); int k=PK[U->body][2]; Hadd(T,k,k,&c1,&r1); }
      if(W->body>=0 && W->nd==3){ bcross(&c1,&r1,&U->X,&W->DD); int k=PK[W->body][2]; Hadd(T,k,k,&c1,&r1); }
      if(U->body>=0 && W->body>=0) for(int s=0;s<U->nd;s++) for(int e=0;e<W->nd;e++){ bcross(&c1,&r1,&U->D[s],&W->D[e]); Hadd(T,PK[U->body][s],PK[W->body][e],&c1,&r1); }
      Iclear(&c1); Iclear(&r1);
    } }
  if(ok){ /* runs and angle test: S/4 + runs/MD < 2 */
    Isetsi(&a,runs); Imul(&a,&a,&RUNSTEP); Iadd(&T->F,&T->F,&a);
    Imuld(&S,&S,0.25); Isetsi(&a,runs); Isetsi(&b,MD); Idivpos(&a,&a,&b); Iadd(&S,&S,&a);
    Isetsi(&a,nobt); Isetsi(&b,2); Idivpos(&a,&a,&b); Iadd(&S,&S,&a); Isetsi(&b,2); if(!Ilt(&S,&b)) ok=0; }
  Iclear(&S);Iclear(&c);Iclear(&r);Iclear(&d);Iclear(&a);Iclear(&b);Iclear(&t);Iclear(&u);
  return ok;
}
/* returns 1 if leaf certified; *Lout = lower end of bound */
static int check_leaf(const Leaf *L, double *Lout){
  mpq_t cq[MAXNP], hq[MAXNP]; for(int k=0;k<NP;k++){ mpq_init(cq[k]); mpq_init(hq[k]); } box_q(L,cq,hq);
  I c[MAXNP], h[MAXNP]; for(int k=0;k<NP;k++){ Iinit(&c[k]); Iinit(&h[k]); Isetq(&c[k],cq[k]); Isetq(&h[k],hq[k]);
    if(!mpfr_equal_p(c[k].lo,c[k].hi)||!mpfr_equal_p(h[k].lo,h[k].hi)){ fprintf(stderr,"box not exactly representable\n"); exit(3);} }
  BodyC bc[MAXBODY];
  for(int b=0;b<NBOD;b++){ BodyC *B=&bc[b]; Iinit(&B->tx);Iinit(&B->ty);Iinit(&B->co);Iinit(&B->si);Iinit(&B->hxy);Iinit(&B->hp);
    int kx=PK[b][0],ky=PK[b][1],kp=PK[b][2]; B->kp=kp; Iset(&B->tx,&c[kx]); Iset(&B->ty,&c[ky]);
    I a,t; Iinit(&a); Iinit(&t); Imul(&a,&h[kx],&h[kx]); Imul(&t,&h[ky],&h[ky]); Iadd(&a,&a,&t); Isqrt(&B->hxy,&a); Iclear(&a); Iclear(&t);
    if(kp>=0){ Itrig(&B->co,&B->si,&c[kp]); Iset(&B->hp,&h[kp]); } else { Isetsi(&B->co,1); Isetsi(&B->si,0); Isetsi(&B->hp,0); } }
  const uint8_t *p=BUF+L->pos; int nw=*p++; int ok= nw>0;
  static __thread Tay *Tw=0, *Tc=0; if(!Tw){ Tw=malloc(sizeof(Tay)); Tc=malloc(sizeof(Tay)); Tinit(Tw); Tinit(Tc); }
  Isetsi(&Tc->F,0); for(int k=0;k<NP;k++){ Isetsi(&Tc->g[k],0); for(int l=0;l<NP;l++){ Isetsi(&Tc->Hc[k][l],0); Isetsi(&Tc->Hr[k][l],0);} }
  mpq_t lsum, lq; mpq_init(lsum); mpq_init(lq);
  for(int w=0; w<nw && ok; w++){
    Isetsi(&Tw->F,0); for(int k=0;k<NP;k++){ Isetsi(&Tw->g[k],0); for(int l=0;l<NP;l++){ Isetsi(&Tw->Hc[k][l],0); Isetsi(&Tw->Hr[k][l],0);} }
    size_t adv; double lam; if(!witness(p,&adv,bc,Tw,&lam)) ok=0; p+=adv;
    if(!(lam>=0.0) || lam!=lam || lam>1.0){ ok=0; break; }
    mpq_set_d(lq,lam); mpq_add(lsum,lsum,lq);
    I la; Iinit(&la); Isetd(&la,lam); I t; Iinit(&t);
    Imul(&t,&Tw->F,&la); Iadd(&Tc->F,&Tc->F,&t);
    for(int k=0;k<NP;k++){ Imul(&t,&Tw->g[k],&la); Iadd(&Tc->g[k],&Tc->g[k],&t);
      for(int l=0;l<NP;l++){ Imul(&t,&Tw->Hc[k][l],&la); Iadd(&Tc->Hc[k][l],&Tc->Hc[k][l],&t); Imul(&t,&Tw->Hr[k][l],&la); Iadd(&Tc->Hr[k][l],&Tc->Hr[k][l],&t); } }
    Iclear(&la); Iclear(&t); }
  if(ok && mpq_cmp_ui(lsum,1,1)>0) ok=0;
  mpq_clear(lsum); mpq_clear(lq);
  if(ok){ I Lb, G, al, t, u, two; Iinit(&Lb);Iinit(&G);Iinit(&al);Iinit(&t);Iinit(&u);Iinit(&two); Iset(&Lb,&Tc->F);
    for(int k=0;k<NP;k++){
      Iabs(&G,&Tc->g[k]); Isub(&al,&Tc->Hc[k][k],&Tc->Hr[k][k]); Imuld(&al,&al,0.5);
      /* t = 2 al h */
      Imul(&t,&al,&h[k]); Imuld(&t,&t,2.0);
      if(Ipos(&al) && Ilt(&G,&t)){ Imul(&u,&G,&G); Imuld(&t,&al,4.0); Idivpos(&u,&u,&t); Isub(&Lb,&Lb,&u); }
      else if(Ipos(&al) && Ige(&G,&t)){ Imul(&u,&G,&h[k]); Isub(&Lb,&Lb,&u); Imul(&u,&al,&h[k]); Imul(&u,&u,&h[k]); Iadd(&Lb,&Lb,&u); }
      else { Imul(&u,&G,&h[k]); Isub(&Lb,&Lb,&u); Iabs(&t,&al); Isub(&t,&al,&t); Imuld(&t,&t,0.5); Imul(&t,&t,&h[k]); Imul(&t,&t,&h[k]); Iadd(&Lb,&Lb,&t); }
      for(int l=0;l<NP;l++) if(l!=k){ Iabs(&u,&Tc->Hc[k][l]); Iadd(&u,&u,&Tc->Hr[k][l]); Imul(&u,&u,&h[k]); Imul(&u,&u,&h[l]); Imuld(&u,&u,0.5); Isub(&Lb,&Lb,&u); } }
    I tau; Iinit(&tau); Isetq(&tau,TAUQ); ok = Ilt(&tau,&Lb); *Lout=mpfr_get_d(Lb.lo,MPFR_RNDD); Iclear(&tau);
    Iclear(&Lb);Iclear(&G);Iclear(&al);Iclear(&t);Iclear(&u);Iclear(&two); }
  for(int b=0;b<NBOD;b++){ BodyC *B=&bc[b]; Iclear(&B->tx);Iclear(&B->ty);Iclear(&B->co);Iclear(&B->si);Iclear(&B->hxy);Iclear(&B->hp); }
  for(int k=0;k<NP;k++){ Iclear(&c[k]); Iclear(&h[k]); mpq_clear(cq[k]); mpq_clear(hq[k]); }
  return ok;
}
static long NEXT=0, FAILS=0, DONE=0; static double MINL=1e9; static long FIRSTFAIL=-1;
static pthread_mutex_t MU=PTHREAD_MUTEX_INITIALIZER;
static void *work(void *arg){
  for(;;){ long s=__sync_fetch_and_add(&NEXT,256); if(s>=NLV) break; long e=s+256<NLV? s+256: NLV;
    double mloc=1e9; long fl=0, ff=-1;
    for(long i=s;i<e;i++){ int ok; double Lb=1e9;
      if(LV[i].kind==254) ok=check_excl(&LV[i]); else { ok=check_leaf(&LV[i],&Lb); if(ok && Lb<mloc) mloc=Lb; }
      if(!ok){ fl++; if(ff<0) ff=i; } }
    pthread_mutex_lock(&MU); FAILS+=fl; DONE+=e-s; if(mloc<MINL) MINL=mloc; if(ff>=0 && (FIRSTFAIL<0||ff<FIRSTFAIL)) FIRSTFAIL=ff; pthread_mutex_unlock(&MU); }
  return 0;
}
int main(int argc, char **argv){
  if(argc<3){ fprintf(stderr,"usage: verify_mpfr HEADER.json CERT.bin [NTHREADS] [TAU_OVERRIDE]\n"); return 2; }
  int nth= argc>3? atoi(argv[3]): 8;
  if(!read_header(argv[1])){ printf("REJECT: unreadable header\n"); return 1; }
  if(argc>4){ if(mpq_set_str(TAUQ,argv[4],10)!=0){ /* decimal */ mpf_t f; mpf_init2(f,256); mpf_set_str(f,argv[4],10); mpq_set_f(TAUQ,f); mpf_clear(f);} mpq_canonicalize(TAUQ); }
  printf("verifier B (MPFR %s, %d-bit endpoint intervals): bodies",mpfr_get_version(),PR); for(int b=0;b<NBOD;b++) printf(" %d",BOD[b]); gmp_printf(", tau = %Qd\n",TAUQ);
  setup_constants();
  int okg=global_checks();
  BUF=(uint8_t*)slurp(argv[2],&BLEN); if(!BUF){ printf("REJECT: cannot read certificate\n"); return 1; }
  if(!walk()){ printf("REJECT: malformed certificate tree\n"); return 1; }
  long ne=0; for(long i=0;i<NLV;i++) ne+=LV[i].kind==254;
  printf("  tree complete: %ld leaves (%ld Taylor, %ld excluded)\n",NLV,NLV-ne,ne);
  pthread_t th[256]; if(nth>256) nth=256;
  for(int i=0;i<nth;i++) pthread_create(&th[i],0,work,0); for(int i=0;i<nth;i++) pthread_join(th[i],0);
  printf("  leaves checked: %ld, failures: %ld, min certified leaf bound: %.12f\n",DONE,FAILS,MINL);
  if(FIRSTFAIL>=0) printf("  first failing leaf index: %ld\n",FIRSTFAIL);
  int good= okg && FAILS==0 && DONE==NLV;
  gmp_printf("VERIFIER B RESULT: %s  (tau = %Qd)\n", good?"PASS":"FAIL", TAUQ);
  return good?0:1;
}
