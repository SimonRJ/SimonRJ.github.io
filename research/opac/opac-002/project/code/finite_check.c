// Independent rerun of the finite check in the proof of Theorem 1.6 of arXiv:2209.12239:
//   (1) 39 <= n <= 11522, 0 <= m <= n-3;  (2) 11523 <= n <= NMAX, 0 <= m <= floor(2 sqrt n).
// D(m,n) = N(m,n)-N(m+1,n) = sum_{r>=1} (-1)^{r+1} [p(w) - 2p(w+r) + p(w+2r)],  w = n - (3r^2+(2m+3)r)/2   (paper (5.2)).
// p(k) exact (multi-limb two's complement, pentagonal recurrence), then each p(k) rounded to a double
// mantissa with relative error < 2^-50, and D evaluated in double with a rigorous a-priori error bound.
// Any (m,n) not certified this way is written out for an exact recheck.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <omp.h>
typedef unsigned __int128 u128;
static int NMAX;
static uint64_t **P; static int *LEN;
static double *F; static int *EX;   // p(k) ~ F[k]*2^EX[k], F in [0.5,1)
static int nlimbs(long k){ double bits = M_PI*sqrt(2.0*k/3.0)/log(2.0) + 3; return (int)(bits/64)+1; }
static void addto(uint64_t *acc, int L, const uint64_t *x, int lx, int sign){
  // acc += sign*x  (mod 2^(64L)), x nonnegative with lx limbs
  if(sign>0){ u128 c=0; for(int i=0;i<L;i++){ u128 s=(u128)acc[i]+(i<lx?x[i]:0)+c; acc[i]=(uint64_t)s; c=s>>64; } }
  else { u128 br=0; for(int i=0;i<L;i++){ u128 xi=(i<lx?x[i]:0); u128 d=(u128)acc[i]-xi-br; acc[i]=(uint64_t)d; br=(d>>64)?1:0; } }
}
int main(int argc,char**argv){
  NMAX = argc>1?atoi(argv[1]):925275;
  int SMALL = 11522;
  P = malloc(sizeof(uint64_t*)*(NMAX+1)); LEN=malloc(sizeof(int)*(NMAX+1));
  F = malloc(sizeof(double)*(NMAX+1)); EX = malloc(sizeof(int)*(NMAX+1));
  for(long k=0;k<=NMAX;k++){
    int L = nlimbs(k); LEN[k]=L; P[k]=calloc(L,8);
    if(k==0){ P[0][0]=1; }
    else {
      uint64_t *acc=P[k];
      for(long j=1;;j++){
        long a=j*(3*j-1)/2; if(a>k) break;
        int sg = (j&1)?1:-1;
        addto(acc,L,P[k-a],LEN[k-a]<L?LEN[k-a]:L,sg);
        long b=j*(3*j+1)/2; if(b<=k) addto(acc,L,P[k-b],LEN[k-b]<L?LEN[k-b]:L,sg);
      }
      if(acc[L-1]>>63){ fprintf(stderr,"negative/overflow at k=%ld\n",k); return 1; }
    }
    // mantissa: top two nonzero limbs
    int t=LEN[k]-1; while(t>0 && P[k][t]==0) t--;
    double hi=(double)P[k][t], lo = t>0?(double)P[k][t-1]:0.0;
    int e; double f = frexp(hi + ldexp(lo,-64), &e);
    F[k]=f; EX[k]=e+64*t;
  }
  // spot values for cross-checking with an independent p(n)
  printf("p(100) top: %.17g * 2^%d\n",F[100],EX[100]);
  printf("p(%d) top: %.17g * 2^%d\n",NMAX,F[NMAX],EX[NMAX]);
  fflush(stdout);
  const double d0 = ldexp(1.0,-50), u = ldexp(1.0,-53);
  long checked=0, uncertain=0, negative=0; double worst = 1e300; long wn=0,wm=0;
  FILE *fu = fopen("uncertain.txt","w");
  int BS=256; int nb = (NMAX-39)/BS+1;
  #pragma omp parallel reduction(+:checked,uncertain,negative)
  {
    double *v = malloc(sizeof(double)*(NMAX+1));
    double lworst=1e300; long lwn=0,lwm=0;
    #pragma omp for schedule(dynamic,1)
    for(int bi=0;bi<nb;bi++){
      int n0=39+bi*BS, n1=n0+BS-1; if(n1>NMAX) n1=NMAX;
      int E = EX[n1];
      for(int k=0;k<=n1;k++) v[k]=ldexp(F[k],EX[k]-E);   // exact scaling (or underflow, accounted below)
      for(int n=n0;n<=n1;n++){
        int mmax = n<=SMALL ? n-3 : (int)floor(2*sqrt((double)n));
        while((long)(mmax+1)*(mmax+1) <= 4L*n) mmax++;          // ensure all m <= 2 sqrt n included
        if(n>SMALL && (long)mmax*mmax > 4L*n) mmax--;
        if(n<=SMALL) mmax=n-3;
        for(int m=0;m<=mmax;m++){
          double S=0, A=0; int R=0;
          for(long r=1;;r++){
            long w = n - (3*r*r+(2L*m+3)*r)/2;
            if(w+2*r<0) break;
            double pa = w>=0?v[w]:0, pb = (w+r)>=0?v[w+r]:0, pc=v[w+2*r];
            double t = pa - 2*pb + pc;
            if(r&1) S+=t; else S-=t;
            A += pa + 2*pb + pc; R++;
          }
          // |S - Strue| <= (d0 + (4R+4)u*1.01)*A*1.01 + R*4*2^-1070  (Strue = D*2^-E)
          double bound = (d0 + (4.0*R+4)*u*1.01)*A*1.01 + R*4*ldexp(1.0,-1070);
          checked++;
          if(S > bound){ double rel=(S-bound)/v[n]; if(rel<lworst){lworst=rel;lwn=n;lwm=m;} }
          else { if(S < -bound) negative++;
                 uncertain++;
                 #pragma omp critical
                 fprintf(fu,"%d %d %.6e %.6e\n",n,m,S,bound); }
        }
      }
    }
    #pragma omp critical
    { if(lworst<worst){worst=lworst;wn=lwn;wm=lwm;} }
    free(v);
  }
  fclose(fu);
  printf("checked %ld pairs, certified positive %ld, uncertain %ld (of which surely negative %ld)\n",checked,checked-uncertain,uncertain,negative);
  printf("smallest certified (D - bound)/p(n) = %.4e at n=%ld m=%ld\n",worst,wn,wm);
  return 0;
}
