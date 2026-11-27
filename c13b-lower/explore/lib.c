#include "core.h"
void c_setup(int nb, int *ns, int kg){ KG=kg; setup(nb,ns); }
double c_area(double *p){ return area_lb(p); }
int c_witness_n(double *p){ Witness W; witness_at(p,&W); return W.n; }
