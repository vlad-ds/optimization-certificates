/* random-restart hill climbing on the point area function, reuse bnb.c bound() */
#define main bnb_main
#include "bnb.c"
#undef main
static double rnd(){ return rand()/(RAND_MAX+1.0); }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); fscanf(f,"%lf %lf %d %d",&T,&margin,&maxdepth,&K);
  for(int k=0;k<K;k++){char t[4]; fscanf(f,"%s %lf %lf",t,&cc[k],&ss[k]); typ[k]=t[0];}
  D=2*K-1; double lo[MAXD],hi[MAXD]; for(int d=0;d<D;d++) fscanf(f,"%lf %lf",&lo[d],&hi[d]); fclose(f);
  int N=atoi(argv[2]); srand(atoi(argv[3]));
  double best=0, bz[MAXD];
  for(int it=0;it<N;it++){
    double z[MAXD]; for(int d=0;d<D;d++) z[d]=lo[d]+(hi[d]-lo[d])*rnd();
    double v=bound(z,z); if(v<0.5) continue;
    double step=0.3;
    while(step>1e-9){
      int imp=0;
      for(int d=0;d<D;d++) for(int sg=-1;sg<=1;sg+=2){
        double z2[MAXD]; memcpy(z2,z,sizeof z2); z2[d]+=sg*step;
        if(z2[d]<lo[d]||z2[d]>hi[d]) continue;
        double v2=bound(z2,z2); if(v2>v+1e-14){v=v2; memcpy(z,z2,sizeof z2); imp=1;}
      }
      /* random direction moves */
      for(int r=0;r<2*D;r++){ double z2[MAXD]; int ok=1; for(int d=0;d<D;d++){ z2[d]=z[d]+step*(2*rnd()-1); if(z2[d]<lo[d]||z2[d]>hi[d]) ok=0;} if(!ok) continue; double v2=bound(z2,z2); if(v2>v+1e-14){v=v2; memcpy(z,z2,sizeof z2); imp=1;} }
      if(!imp) step*=0.5;
    }
    if(v>best){best=v; memcpy(bz,z,sizeof bz); printf("%d %.9f :",it,best); for(int d=0;d<D;d++) printf(" %.5f",bz[d]); printf("\n"); fflush(stdout);}
  }
  return 0;
}
