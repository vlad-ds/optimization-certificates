/* Independent certificate checker. Bernstein controls enclose the polynomial
   part on each subinterval, and hulls of Q and -Q enclose the log arguments. */
#include <ctype.h>
#include <math.h>
#include <limits.h>
#if ULONG_MAX < 18446744073709551615ULL
#error This checker requires a 64-bit unsigned long.
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>
#include <mpfr.h>
#define DOWN MPFR_RNDD
#define UP MPFR_RNDU
#define NEAR MPFR_RNDN
#define MAXP 256
#define MAXD 256

static FILE *input;
static void reject(const char *s){printf("REJECT %s\n",s);exit(1);}
static int word(char *s, size_t cap){
    int ch; size_t len=0;
    do ch=fgetc(input); while(ch!=EOF && isspace(ch));
    while(ch!=EOF && !isspace(ch)){
        if(len+1>=cap) reject("format");
        s[len++]=(char)ch;ch=fgetc(input);
    }
    s[len]=0; return len>0;
}
static void integer(mpz_t z){
    char s[34];if(!word(s,sizeof(s)))reject("format");
    size_t i=(s[0]=='-');if(strlen(s+i)>30||!s[i])reject("format");
    for(;s[i];i++)if(!isdigit((unsigned char)s[i]))reject("format");
    if(mpz_set_str(z,s,10))reject("format");
}
static long smallint(void){
    mpz_t z;mpz_init(z);integer(z);
    if(!mpz_fits_slong_p(z))reject("format");
    long v=mpz_get_si(z);mpz_clear(z);return v;
}
static void quotient(mpq_t q,const mpz_t num,const mpz_t den){
    mpq_set_num(q,num);mpq_set_den(q,den);mpq_canonicalize(q);
}
static void scale(mpq_t y,const mpq_t x,long a,unsigned long b){
    mpq_t r;mpq_init(r);mpq_set_si(r,a,b);mpq_canonicalize(r);mpq_mul(y,x,r);mpq_clear(r);
}
static mpq_t weight[MAXP],moment[MAXD+1],L,target,xmin;
static mpz_t poly[MAXP][41];
static int deg[MAXP],count,n,gd,offset[MAXP],stride;
static mpfr_t constant,goal;
static mpfr_t *newvec(int nval){
    mpfr_t *v=malloc((size_t)nval*sizeof(mpfr_t));if(!v)reject("memory");
    for(int i=0;i<nval;i++)mpfr_init(v[i]);
    return v;
}
static void freevec(mpfr_t *v,int nval){for(int i=0;i<nval;i++)mpfr_clear(v[i]);free(v);}
/* Positive rational weight times upper bound for log(q), rounded upward. */
static void subtract_log(mpfr_t result,const mpfr_t bound,const mpq_t w){
    mpfr_t t;mpfr_init(t);mpfr_log(t,bound,UP);
    mpfr_mul_q(t,t,w,UP);mpfr_sub(result,result,t,DOWN);mpfr_clear(t);
}
static void tails_and_constant(void){
    mpq_t energy_penalty,sumabs,v,r,beta,height;
    mpq_inits(energy_penalty,sumabs,v,r,beta,height,NULL);
    for(int k=1;k<=n;k++){
        mpq_mul(v,moment[k],moment[k]);mpq_mul(v,v,L);scale(v,v,2,k);
        mpq_add(energy_penalty,energy_penalty,v);
        mpq_abs(v,moment[k]);mpq_mul(v,v,L);scale(v,v,4,k);mpq_add(sumabs,sumabs,v);
    }
    mpfr_t t,left,right,ellog;mpfr_inits(t,left,right,ellog,(mpfr_ptr)0);
    mpfr_set_ui(t,4,NEAR);mpfr_log(ellog,t,UP);mpfr_mul_q(ellog,ellog,L,UP);
    mpfr_neg(constant,ellog,DOWN);mpfr_sub_q(constant,constant,energy_penalty,DOWN);
    mpfr_sub_q(left,constant,sumabs,DOWN);
    mpfr_log(right,t,DOWN);mpfr_mul_q(right,right,L,DOWN);
    mpfr_sub_q(right,right,energy_penalty,DOWN);mpfr_sub_q(right,right,sumabs,DOWN);
    mpfr_add_ui(right,right,16,DOWN);scale(beta,L,2,1);
    for(int j=0;j<count;j++){
        mpq_set_ui(height,0,1);mpq_set_ui(v,0,1);
        for(int i=0;i<=deg[j];i++){
            mpq_set_z(r,poly[j][i]);mpq_abs(r,r);
            mpq_add(height,height,r);mpq_mul(v,v,xmin);mpq_add(v,v,r);
        }
        mpfr_set_q(t,v,UP);subtract_log(left,t,weight[j]);
        mpfr_set_q(t,height,UP);subtract_log(right,t,weight[j]);
        scale(v,weight[j],deg[j],1);mpq_add(beta,beta,v);
    }
    if(mpfr_cmp(left,goal)<=0)reject("left");
    mpfr_set_ui(t,16,NEAR);subtract_log(right,t,beta);
    if(mpq_cmp_ui(beta,16,1)>=0||mpfr_cmp(right,goal)<=0)reject("right");
    mpq_clears(energy_penalty,sumabs,v,r,beta,height,NULL);
    mpfr_clears(t,left,right,ellog,(mpfr_ptr)0);
}
static void controls(mpfr_t *b){
    /* Closed form for T_k(2u-1) in the Bernstein basis, elevated to gd. */
    mpz_t choose,a,z,z2;mpz_inits(choose,a,z,z2,NULL);
    mpq_t s,v,w;mpq_inits(s,v,w,NULL);
    for(int j=0;j<=gd;j++){
        mpq_set_ui(s,16*j,gd);mpq_canonicalize(s);
        mpz_bin_uiui(choose,gd,j);
        for(int k=1;k<=n;k++){
            mpz_set_ui(a,0);
            for(int i=0;i<=k;i++){
                if(j<i||j-i>gd-k)continue;
                mpz_bin_uiui(z,2*k,2*i);mpz_bin_uiui(z2,gd-k,j-i);mpz_mul(z,z,z2);
                if((k-i)%2)mpz_sub(a,a,z);else mpz_add(a,a,z);
            }
            quotient(v,a,choose);mpq_mul(v,v,moment[k]);mpq_mul(v,v,L);
            scale(v,v,4,k);mpq_add(s,s,v);
        }
        mpfr_set_q(b[j],s,DOWN);mpfr_add(b[j],b[j],constant,DOWN);
    }
    for(int j=0;j<count;j++)for(int i=0;i<=deg[j];i++){
        mpq_set_ui(s,0,1);
        for(int k=0;k<=i;k++){
            mpz_bin_uiui(a,i,k);mpz_mul(a,a,poly[j][deg[j]-k]);
            mpz_mul_2exp(a,a,4*k);mpz_bin_uiui(choose,deg[j],k);
            quotient(v,a,choose);mpq_add(s,s,v);
        }
        int ix=offset[j]+i;
        mpfr_set_q(b[ix],s,UP);mpq_neg(w,s);mpfr_set_q(b[ix+deg[j]+1],w,UP);
    }
    mpq_clears(s,v,w,NULL);mpz_clears(choose,a,z,z2,NULL);
}
static void split(mpfr_t *src,mpfr_t *l,mpfr_t *r,int d,mpfr_rnd_t dir,mpfr_t *work){
    for(int j=0;j<=d;j++)mpfr_set(work[j],src[j],dir);
    for(int j=0;j<=d;j++){
        mpfr_set(l[j],work[0],dir);mpfr_set(r[d-j],work[d-j],dir);
        for(int k=0;k<d-j;k++){
            mpfr_add(work[k],work[k],work[k+1],dir);mpfr_div_2ui(work[k],work[k],1,dir);
        }
    }
}
static long checks=0,leaves=0;
static mpfr_t *banks[50][2],*scratch;
static void visit(mpfr_t *b,int level){
    mpfr_t f,upper;mpfr_inits(f,upper,(mpfr_ptr)0);checks++;
    mpfr_set(f,b[0],DOWN);
    for(int k=1;k<=gd;k++)mpfr_min(f,f,b[k],DOWN);
    for(int j=0;j<count;j++){
        mpfr_set(upper,b[offset[j]],UP);
        for(int i=1;i<2*(deg[j]+1);i++)mpfr_max(upper,upper,b[offset[j]+i],UP);
        subtract_log(f,upper,weight[j]);
    }
    int pass=mpfr_number_p(f)&&mpfr_cmp(f,goal)>0;
    mpfr_clears(f,upper,(mpfr_ptr)0);
    if(pass){leaves++;return;}
    if(level>=38)reject("interior");
    if(!banks[level][0])for(int s=0;s<2;s++)banks[level][s]=newvec(stride);
    mpfr_t *l=banks[level][0],*r=banks[level][1];
    split(b,l,r,gd,DOWN,scratch);
    for(int j=0;j<count;j++)for(int s=0;s<2;s++){
        int ix=offset[j]+s*(deg[j]+1);
        split(b+ix,l+ix,r+ix,deg[j],UP,scratch);
    }
    visit(l,level+1);visit(r,level+1);
}
static void fourier(void){
    mpz_t den,m,a,b,w,g;mpz_inits(den,m,a,b,w,g,NULL);
    mpq_inits(L,target,xmin,NULL);mpfr_inits(constant,goal,(mpfr_ptr)0);
    integer(den);integer(m);integer(a);integer(b);
    if(mpz_sgn(den)<=0||mpz_sgn(b)<=0)reject("denominator");
    if(mpz_sgn(a)<=0||mpz_cmp(a,b)>=0)reject("left");
    if(smallint()!=16)reject("right");
    quotient(target,m,den);mpfr_set_q(goal,target,UP);quotient(xmin,a,b);
    integer(w);if(mpz_sgn(w)<0)reject("L");quotient(L,w,den);
    long nn=smallint();integer(w);if(nn<0||nn>MAXD||mpz_cmp(w,den))reject("mass");
    n=(int)nn;gd=n?n:1;
    for(int k=1;k<=n;k++){mpq_init(moment[k]);integer(w);quotient(moment[k],w,den);}
    long cc=smallint();if(cc<1||cc>MAXP)reject("count");count=(int)cc;
    int hasx=0;stride=gd+1;
    for(int j=0;j<count;j++){
        integer(w);if(mpz_sgn(w)<=0)reject("weight");
        mpq_init(weight[j]);quotient(weight[j],w,den);
        long dd=smallint();if(dd<1||dd>40)reject("degree");
        deg[j]=(int)dd;mpz_set_ui(g,0);
        for(int k=0;k<=dd;k++){
            mpz_init(poly[j][k]);integer(poly[j][k]);mpz_gcd(g,g,poly[j][k]);
        }
        if(mpz_sgn(poly[j][0])<=0)reject("leading");
        if(mpz_cmp_ui(g,1))reject("primitive");
        for(int i=0;i<j;i++)if(deg[i]==dd){
            int k=0;while(k<=dd&&!mpz_cmp(poly[i][k],poly[j][k]))k++;
            if(k>dd)reject("duplicate");
        }
        if(dd==1&&!mpz_cmp_ui(poly[j][0],1)&&!mpz_sgn(poly[j][1]))hasx=1;
        offset[j]=stride;stride+=2*(deg[j]+1);
    }
    if(!hasx)reject("missing-x");
    char extra[34];if(word(extra,sizeof(extra)))reject("trailing");
    tails_and_constant();mpfr_t *base=newvec(stride);controls(base);
    scratch=newvec(MAXD+1);visit(base,0);
    printf("PASS MPFR leaves=%ld checks=%ld left=ok right=ok\n",leaves,checks);
    freevec(base,stride);freevec(scratch,MAXD+1);
}
/* Directed interval operations used only by the C hat checker. */
typedef struct {mpfr_t lo,hi;} Iv;
static void ii(Iv *x){mpfr_init(x->lo);mpfr_init(x->hi);}
static void icopy(Iv *x,const Iv *y){mpfr_set(x->lo,y->lo,DOWN);mpfr_set(x->hi,y->hi,UP);}
static void izero(Iv *x){mpfr_set_zero(x->lo,1);mpfr_set_zero(x->hi,1);}
static Iv pool[1000];static int top=0;
static Iv *tmp(void){if(top==1000)reject("workspace");return &pool[top++];}
static Iv *iq(const mpq_t x){Iv *r=tmp();mpfr_set_q(r->lo,x,DOWN);mpfr_set_q(r->hi,x,UP);return r;}
static Iv *ui(unsigned long n){Iv *r=tmp();mpfr_set_ui(r->lo,n,DOWN);mpfr_set_ui(r->hi,n,UP);return r;}
static Iv *add(const Iv*x,const Iv*y){Iv*r=tmp();mpfr_add(r->lo,x->lo,y->lo,DOWN);mpfr_add(r->hi,x->hi,y->hi,UP);return r;}
static Iv *sub(const Iv*x,const Iv*y){Iv*r=tmp();mpfr_sub(r->lo,x->lo,y->hi,DOWN);mpfr_sub(r->hi,x->hi,y->lo,UP);return r;}
static Iv *neg(const Iv*x){Iv*r=tmp();mpfr_neg(r->lo,x->hi,DOWN);mpfr_neg(r->hi,x->lo,UP);return r;}
static mpfr_t aux1;
static Iv *mul(const Iv*x,const Iv*y){
    Iv*r=tmp();
    if(mpfr_sgn(x->lo)>=0){
        mpfr_mul(r->lo,x->hi,y->lo,DOWN);
        if(mpfr_sgn(y->lo)>=0)mpfr_mul(r->lo,x->lo,y->lo,DOWN);
        mpfr_mul(r->hi,mpfr_sgn(y->hi)<0?x->lo:x->hi,y->hi,UP);
    }else if(mpfr_sgn(x->hi)<=0){
        mpfr_mul(r->lo,mpfr_sgn(y->hi)<0?x->hi:x->lo,y->hi,DOWN);
        mpfr_mul(r->hi,mpfr_sgn(y->lo)<0?x->lo:x->hi,y->lo,UP);
    }else if(mpfr_sgn(y->lo)>=0){
        mpfr_mul(r->lo,x->lo,y->hi,DOWN);mpfr_mul(r->hi,x->hi,y->hi,UP);
    }else if(mpfr_sgn(y->hi)<=0){
        mpfr_mul(r->lo,x->hi,y->lo,DOWN);mpfr_mul(r->hi,x->lo,y->lo,UP);
    }else{
        mpfr_mul(r->lo,x->lo,y->hi,DOWN);mpfr_mul(aux1,x->hi,y->lo,DOWN);
        mpfr_min(r->lo,r->lo,aux1,DOWN);
        mpfr_mul(r->hi,x->lo,y->lo,UP);mpfr_mul(aux1,x->hi,y->hi,UP);
        mpfr_max(r->hi,r->hi,aux1,UP);
    }
    return r;
}
static Iv *times(const Iv*x,long n){
    Iv*r=tmp();mpfr_mul_si(r->lo,n<0?x->hi:x->lo,n,DOWN);
    mpfr_mul_si(r->hi,n<0?x->lo:x->hi,n,UP);return r;
}
static Iv *by(const Iv*x,unsigned long n){Iv*r=tmp();mpfr_div_ui(r->lo,x->lo,n,DOWN);mpfr_div_ui(r->hi,x->hi,n,UP);return r;}
static Iv *recip(const Iv*x){
    if(mpfr_sgn(x->lo)<=0&&mpfr_sgn(x->hi)>=0)reject("division");
    Iv*r=tmp();mpfr_ui_div(r->lo,1,x->hi,DOWN);mpfr_ui_div(r->hi,1,x->lo,UP);return r;
}
static Iv *absi(const Iv*x){Iv*r=tmp();mpfr_abs(r->lo,x->lo,DOWN);mpfr_abs(r->hi,x->hi,UP);
    if(mpfr_sgn(x->hi)<=0){mpfr_abs(r->lo,x->hi,DOWN);mpfr_abs(r->hi,x->lo,UP);}
    else if(mpfr_sgn(x->lo)<0){mpfr_set_zero(r->lo,1);mpfr_abs(aux1,x->lo,UP);mpfr_max(r->hi,r->hi,aux1,UP);}
    return r;
}
static Iv *lniv(const Iv*x){if(mpfr_sgn(x->lo)<=0)reject("log");Iv*r=tmp();mpfr_log(r->lo,x->lo,DOWN);mpfr_log(r->hi,x->hi,UP);return r;}
static void accum(Iv*x,const Iv*y){mpfr_add(x->lo,x->lo,y->lo,DOWN);mpfr_add(x->hi,x->hi,y->hi,UP);}
static void rational(mpq_t q){
    char s[240];if(!word(s,sizeof(s)))reject("format");
    char*slash=strchr(s,'/');if(!slash)reject("format");
    *slash=0;char *ns=s,*ds=slash+1;
    for(int i=0;i<2;i++){char*p=i?ds:ns;if(*p=='-')p++;
        if(!*p||strlen(p)>110)reject("format");
        for(;*p;p++)if(!isdigit((unsigned char)*p))reject("format");}
    if(mpz_set_str(mpq_numref(q),ns,10)||mpz_set_str(mpq_denref(q),ds,10))reject("format");
    if(mpz_sgn(mpq_denref(q))<=0)reject("denominator");mpq_canonicalize(q);
}
static int qsign(int j,const mpq_t x){
    mpq_t y,c;mpq_inits(y,c,NULL);
    for(int k=0;k<=deg[j];k++){mpq_mul(y,y,x);mpq_set_z(c,poly[j][k]);mpq_add(y,y,c);}
    int s=mpq_sgn(y);mpq_clears(y,c,NULL);return s;
}
typedef struct {Iv x,w; int logarithm;} Source;
static Source *source;static int ns,nroot;
static Iv hmass,htar,hleft,hright,basec,q34;
static mpq_t *qvec(int n){mpq_t*v=malloc(n*sizeof(mpq_t));if(!v)reject("memory");for(int i=0;i<n;i++)mpq_init(v[i]);return v;}
static void source_new(const Iv*x,const Iv*w,int logarithm){
    Source*s=&source[ns++];ii(&s->x);ii(&s->w);icopy(&s->x,x);icopy(&s->w,w);s->logarithm=logarithm;
}
static void hat_data(void){
    mpq_t m,a,b,l,r,prev,w,z,declared,sum,beta;
    mpq_inits(m,a,b,l,r,prev,w,z,declared,sum,beta,NULL);
    rational(m);rational(a);rational(b);
    if(mpq_sgn(a)<=0||mpq_cmp_ui(a,1,1)>=0)reject("left");
    if(mpq_cmp_ui(b,8,1))reject("right");
    ii(&htar);ii(&hleft);ii(&hright);ii(&hmass);ii(&basec);ii(&q34);
    icopy(&htar,iq(m));icopy(&hleft,iq(a));icopy(&hright,iq(b));
    icopy(&q34,by(ui(3),4));izero(&basec);
    long cc=smallint();if(cc<1||cc>MAXP)reject("count");count=(int)cc;
    source=calloc(20000+40*MAXP,sizeof(Source));if(!source)reject("memory");
    mpz_t gcd;mpz_init(gcd);int hasx=0;
    for(int j=0;j<count;j++){
        top=0;rational(w);if(mpq_sgn(w)<=0)reject("weight");mpq_init(weight[j]);mpq_set(weight[j],w);
        long d=smallint();if(d<1||d>40)reject("degree");deg[j]=(int)d;
        scale(z,w,d,1);mpq_add(beta,beta,z);mpz_set_ui(gcd,0);
        for(int k=0;k<=d;k++){mpz_init(poly[j][k]);integer(poly[j][k]);mpz_gcd(gcd,gcd,poly[j][k]);}
        if(mpz_sgn(poly[j][0])<=0)reject("leading");if(mpz_cmp_ui(gcd,1))reject("primitive");
        for(int i=0;i<j;i++)if(deg[i]==d){
            int k=0;while(k<=d&&!mpz_cmp(poly[i][k],poly[j][k]))k++;if(k>d)reject("duplicate");
        }
        if(d==1&&!mpz_cmp_ui(poly[j][0],1)&&!mpz_sgn(poly[j][1]))hasx=1;
        mpq_set_z(z,poly[j][0]);accum(&basec,neg(mul(iq(w),lniv(iq(z)))));
        for(int k=0;k<d;k++){
            top=0;rational(l);rational(r);
            if(mpq_sgn(l)<0||mpq_cmp(l,r)>0||mpq_cmp(r,b)>=0||(k&&mpq_cmp(prev,l)>=0))reject("roots");
            int sl=qsign(j,l),sr=qsign(j,r);
            if(mpq_cmp(l,r)?sl*sr>=0:sl!=0)reject("roots");
            if(mpq_sgn(r)&&mpq_cmp(l,a)<=0)reject("left");
            mpq_set(prev,r);
            Iv *x=iq(l);mpfr_set_q(x->hi,r,UP);source_new(x,neg(iq(w)),1);
        }
    }
    if(!hasx)reject("missing-x");nroot=ns;
    long n=smallint();if(n<3||n>20000)reject("nodes");
    rational(declared);if(mpq_sgn(declared)<=0)reject("L");
    mpq_t *node=qvec((int)n),*height=qvec((int)n),*slope=qvec((int)n+1);
    for(int i=0;i<n;i++){
        rational(node[i]);
        if((i&&mpq_cmp(node[i],node[i-1])<=0)||mpq_cmp(node[i],a)<=0||mpq_cmp(node[i],b)>=0)reject("nodes");
    }
    for(int i=1;i<n-1;i++){
        rational(w);if(mpq_sgn(w)<0)reject("mass");mpq_add(sum,sum,w);
        mpq_sub(z,node[i+1],node[i-1]);mpq_div(height[i],w,z);mpq_mul_2exp(height[i],height[i],1);
    }
    if(mpq_cmp(sum,declared))reject("mass");top=0;icopy(&hmass,iq(sum));
    scale(z,sum,2,1);mpq_add(beta,beta,z);
    if(mpq_cmp(beta,b)>=0)reject("right");
    char extra[240];if(word(extra,sizeof(extra)))reject("trailing");
    for(int i=1;i<n;i++){
        mpq_sub(w,height[i],height[i-1]);mpq_sub(z,node[i],node[i-1]);mpq_div(slope[i],w,z);
    }
    for(int i=0;i<n;i++){
        mpq_sub(w,slope[i+1],slope[i]);if(!mpq_sgn(w))continue;
        /* Store the coefficient of G in F, namely -2 times the slope jump. */
        top=0;source_new(iq(node[i]),times(iq(w),-2),0);
    }
    for(int i=0;i<n;i++){mpq_clear(node[i]);mpq_clear(height[i]);mpq_clear(slope[i]);}
    mpq_clear(slope[n]);free(node);free(height);free(slope);
    /* Energy: w_i=-2*C_i.  Sum over unordered pairs, divide by 48.
       The polynomial part uses sum(C_i e_i^2)=2s. */
    Iv es,row;ii(&es);ii(&row);izero(&es);
    for(int i=nroot;i<ns;i++){
        izero(&row);
        for(int j=nroot;j<i;j++){
            top=0;Iv*d=sub(&source[i].x,&source[j].x);Iv*sq=mul(d,d);
            accum(&row,mul(&source[j].w,mul(mul(sq,sq),lniv(d))));
        }
        top=0;accum(&es,mul(&source[i].w,&row));
    }
    top=0;Iv*en=sub(by(&es,48),by(times(mul(&hmass,&hmass),25),12));
    accum(&basec,mul(en,recip(&hmass)));
    Iv lb;ii(&lb);icopy(&lb,&basec);
    for(int i=0;i<ns;i++){
        top=0;Source*s=&source[i];Iv*term;
        if(s->logarithm)term=lniv(mpfr_zero_p(s->x.hi)?&hleft:&s->x);
        else term=mul(mul(&s->x,&s->x),sub(by(lniv(&s->x),2),&q34));
        accum(&lb,mul(&s->w,term));
    }
    if(mpfr_cmp(lb.lo,htar.hi)<=0)reject("left");
    top=0;Iv*rb=sub(add(&basec,&hright),mul(iq(beta),lniv(&hright)));
    if(mpfr_cmp(rb->lo,htar.hi)<=0)reject("right");
    printf("tails passed, %d roots and %d nonzero jumps\n",nroot,ns-nroot);fflush(stdout);
    mpq_clears(m,a,b,l,r,prev,w,z,declared,sum,beta,NULL);
}
#define ORDER 42
#define BITS 256
typedef struct{mpz_t a[ORDER+1];int d;} Local;
static unsigned long binom[ORDER+1][ORDER+1];
static mpfr_t tiny;
static void local_init(Local*p){p->d=0;for(int k=0;k<=ORDER;k++)mpz_init(p->a[k]);}
static void local_clear(Local*p){for(int k=0;k<=ORDER;k++)mpz_clear(p->a[k]);}
static void absorb(Local*p,int k,const Iv*v){
    mpz_t lo,hi;mpz_inits(lo,hi,NULL);
    mpfr_mul_2ui(aux1,v->lo,BITS,DOWN);mpfr_get_z(lo,aux1,DOWN);
    mpfr_mul_2ui(aux1,v->hi,BITS,UP);mpfr_get_z(hi,aux1,UP);
    mpz_add(p->a[k],p->a[k],lo);
    if(k){mpz_sub(hi,hi,lo);mpz_sub(p->a[0],p->a[0],hi);}
    if(k>p->d)p->d=k;mpz_clears(lo,hi,NULL);
}
static void shift_local(Local*child,const Local*p,int sgn){
    mpz_t v,t;mpz_inits(v,t,NULL);
    for(int k=0;k<=p->d;k++){
        mpz_set_ui(v,0);
        for(int j=k;j<=p->d;j++){
            mpz_mul_2exp(t,p->a[j],p->d-j);
            if(sgn<0&&((j-k)&1))mpz_submul_ui(v,t,binom[j][k]);
            else mpz_addmul_ui(v,t,binom[j][k]);
        }
        mpz_fdiv_q_2exp(child->a[k],v,p->d);
    }
    mpz_sub_ui(child->a[0],child->a[0],p->d+1);
    child->d=p->d;mpz_clears(v,t,NULL);
}
/* Replace an interval coefficient by a lower polynomial, paying its width
   in the constant. Any discarded Taylor tail is paid in the same place. */
static void far_source(Local*p,const Source*s,const Iv*t,const Iv*h){
    int mark=top;Iv*d=absi(t),*l=lniv(d),*ratio=mul(h,recip(t));
    Iv*base;int start;
    if(s->logarithm){
        absorb(p,0,mul(&s->w,l));base=mul(&s->w,ratio);start=1;
    }else{
        Iv*t2=mul(t,t),*h2=mul(h,h);
        absorb(p,0,mul(&s->w,mul(t2,sub(by(l,2),&q34))));
        absorb(p,1,mul(&s->w,mul(mul(h,t),sub(l,ui(1)))));
        absorb(p,2,by(mul(&s->w,mul(h2,l)),2));
        base=mul(&s->w,mul(h2,ratio));start=3;
    }
    Iv power;ii(&power);icopy(&power,base);
    int stable=top;
    for(int k=start;k<=ORDER+1;k++){
        top=stable;
        unsigned long denom=s->logarithm?(unsigned)k:(unsigned)(k*(k-1)*(k-2));
        Iv*term=by(&power,denom);
        /* |h/t| < 1/4, so the whole remaining tail is <= 2|term|. */
        Iv*bound=times(absi(term),2);
        if(k==ORDER+1||mpfr_cmp(bound->hi,tiny)<0){
            absorb(p,0,neg(bound));break;
        }
        absorb(p,k,term);
        icopy(&power,neg(mul(&power,ratio)));
    }
    mpfr_clear(power.lo);mpfr_clear(power.hi);top=mark;
}
static Iv *dyadic_z(const mpz_t z){
    Iv*v=tmp();mpfr_set_z(v->lo,z,DOWN);mpfr_div_2ui(v->lo,v->lo,BITS,DOWN);
    mpfr_set_z(v->hi,z,UP);mpfr_div_2ui(v->hi,v->hi,BITS,UP);return v;
}
static void near_affine(Iv *value,Iv*slope,const Source*s,const Iv*t,const Iv*h){
    Iv*d=absi(t);
    if(s->logarithm){
        if(mpfr_cmp(d->lo,h->hi)>0){
            accum(value,mul(&s->w,lniv(d)));accum(slope,mul(&s->w,mul(h,recip(t))));
        }else accum(value,mul(&s->w,lniv(add(d,h))));
        return;
    }
    Iv*wh2=mul(&s->w,mul(h,h));
    if(mpfr_cmp(d->lo,h->hi)>0){
        Iv*l=lniv(d);accum(value,mul(&s->w,mul(mul(t,t),sub(by(l,2),&q34))));
        accum(slope,mul(&s->w,mul(mul(h,t),sub(l,ui(1)))));
        Iv*z=tmp();mpfr_sub(z->lo,d->lo,h->hi,DOWN);mpfr_add(z->hi,d->hi,h->hi,UP);
        Iv*curv=by(mul(wh2,lniv(z)),2);
        if(mpfr_sgn(curv->lo)<0)mpfr_add(value->lo,value->lo,curv->lo,DOWN);
    }else{
        Iv*smax=mul(add(d,h),recip(h));
        if(mpfr_cmp_ui(smax->hi,3)>0)reject("precision");
        Iv*g=sub(by(lniv(h),2),&q34);
        accum(value,mul(&s->w,mul(mul(t,t),g)));
        accum(slope,times(mul(&s->w,mul(mul(t,h),g)),2));
        Iv*quad=mul(wh2,g);
        if(mpfr_sgn(quad->lo)<0)mpfr_add(value->lo,value->lo,quad->lo,DOWN);
        Iv*range=tmp();mpfr_set_si(range->lo,-1,DOWN);mpfr_set_ui(range->hi,10,UP);
        accum(value,by(mul(wh2,range),2));
    }
}
static void hat_tree(Local*p,const int*src,int num,unsigned long j,int depth){
    checks++;top=0;
    /* Midpoint and radius of dyadic subinterval of [0,8]. */
    Iv *h=ui(4);mpfr_div_2ui(h->lo,h->lo,depth,DOWN);mpfr_div_2ui(h->hi,h->hi,depth,UP);
    Iv*c=mul(ui(2*j+1),h);Iv*threshold=times(h,4);
    int mark=top;
    int*near=malloc(sizeof(int)*(num+1));if(!near)reject("memory");
    int nn=0;
    for(int i=0;i<num;i++){
        top=mark;const Source*s=&source[src[i]];Iv*t=sub(c,&s->x);
        if(mpfr_cmp(absi(t)->lo,threshold->hi)>0)far_source(p,s,t,h);
        else near[nn++]=src[i];
    }
    /* Discard very small high powers after proving a uniform lower bound. */
    while(p->d>2&&mpz_sizeinbase(p->a[p->d],2)<BITS-54){
        mpz_t a;mpz_init(a);mpz_abs(a,p->a[p->d]);mpz_sub(p->a[0],p->a[0],a);mpz_clear(a);
        mpz_set_ui(p->a[p->d--],0);
    }
    int pass=0;
    if(nn<70){
        top=mark;Iv *v=dyadic_z(p->a[0]),*slope=dyadic_z(p->a[1]);
        int baseline=top;
        for(int k=2;k<=p->d;k++){
            top=baseline;Iv*z=absi(dyadic_z(p->a[k]));mpfr_sub(v->lo,v->lo,z->hi,DOWN);
        }
        for(int i=0;i<nn;i++){
            top=baseline;Source*s=&source[near[i]];near_affine(v,slope,s,sub(c,&s->x),h);
        }
        top=baseline;Iv*z=absi(slope);mpfr_sub(v->lo,v->lo,z->hi,DOWN);
        if(mpfr_number_p(v->lo)&&mpfr_cmp(v->lo,htar.hi)>0)pass=1;
    }
    if(pass)leaves++;
    else{
        if(depth>=48){fprintf(stderr,"failed near %.16g\n",ldexp(8.0*(j+.5),-depth));reject("interior");}
        for(int s=0;s<2;s++){
            Local child;local_init(&child);shift_local(&child,p,2*s-1);
            hat_tree(&child,near,nn,2*j+s,depth+1);local_clear(&child);
        }
    }
    free(near);
}
static void hats(void){
    for(int i=0;i<1000;i++)ii(&pool[i]);
    mpfr_inits(aux1,tiny,(mpfr_ptr)0);
    mpfr_set_ui_2exp(tiny,1,-69,DOWN);
    for(int n=0;n<=ORDER;n++){
        binom[n][0]=binom[n][n]=1;
        for(int j=1;j<n;j++)binom[n][j]=binom[n-1][j-1]+binom[n-1][j];
    }
    hat_data();top=0;
    Local p;local_init(&p);absorb(&p,0,add(&basec,ui(4)));absorb(&p,1,ui(4));
    int*idx=malloc(ns*sizeof(int));if(!idx)reject("memory");for(int i=0;i<ns;i++)idx[i]=i;
    hat_tree(&p,idx,ns,0,0);
    printf("PASS MPFR hats leaves=%ld checks=%ld left=ok right=ok\n",leaves,checks);
    free(idx);local_clear(&p);
}

int main(int argc,char **argv){
    if(argc!=2||!(input=fopen(argv[1],"r")))reject("format");
    char magic[32];if(!word(magic,sizeof(magic)))reject("format");
    mpfr_set_default_prec(256);
    if(!strcmp(magic,"SSS1"))fourier();else if(!strcmp(magic,"SSSH1"))hats();else reject("format");
    fclose(input);return 0;
}
