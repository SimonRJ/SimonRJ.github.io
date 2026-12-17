#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using Z=mpz_class;
int mu(int n){
 int x=1;
 for(int p=2;p*p<=n;p++)if(n%p==0){
  n/=p;x=-x;if(n%p==0)return 0;
 }
 return n>1?-x:x;
}
void check(int r,int N){
 vector<Z> f(r);
 for(int i=1;i<r;i++){
   for(int j=1;j<=r;j++)if(i%j==0&&r%j==0){
    Z c;mpz_bin_uiui(c.get_mpz_t(),r/j,i/j);
    f[i]+=mu(j)*(((j+1)*(i/j))%2?-1:1)*c;
   }
   assert(f[i]%r==0);f[i]/=r;assert(f[i]>0);
 }
 Z sum=0;for(auto&x:f)sum+=x;
 Z bound=1;
 // ordered selections dominate all valid selections
 mpz_pow_ui(bound.get_mpz_t(),sum.get_mpz_t(),N);bound*=N;
 int W=mpz_size(bound.get_mpz_t());
 static_assert(GMP_NUMB_BITS==64);
 vector<Z> g(r);
 Z e=1;
 long long count=0;
 for(int s=1;s<=N;s++){
  for(int j=1;j<r;j++){
   if(j%2){assert(e>=g[j]);g[j]=e-g[j];}
   else g[j]+=e;
   g[j]<<=64*W*j;
  }
  e=0;
  for(int j=1;j<r;j++)mpz_addmul(e.get_mpz_t(),g[j].get_mpz_t(),f[j].get_mpz_t());
  assert(e%s==0);mpz_divexact_ui(e.get_mpz_t(),e.get_mpz_t(),s);
  if(s<41||r*s<=6144)continue;
  auto sz=mpz_size(e.get_mpz_t());auto p=mpz_limbs_read(e.get_mpz_t());
  Z a=0,b=0,c;
  int lo=2*s-1, top=(r%2?(r-1)*s-1:(r-2)*s);
  assert(sz>0 && size_t(W*top)<sz && sz<=size_t(W*(top+2)));
  for(int i=lo;i<=top+1;i++){
    int x=W*i;assert(size_t(x)<sz);
    mpz_import(c.get_mpz_t(),min(size_t(W),sz-x),-1,sizeof(mp_limb_t),0,0,p+x);
    c-=b;
    if(i<=top)assert(c>0);else assert(c==0);
    if(i>=lo+2 && i<=top-r%2){
      assert(b*b>=a*c);count++;
    }
    swap(a,b);swap(b,c);
  }
 }
 long long expected=0;
 for(int s=41;s<=N;s++)if(r*s>6144)expected+=r%2?(r-3)*s-2:(r-4)*s;
 assert(count==expected);
 #pragma omp critical
 cout<<r<<" "<<N<<" "<<count<<" "<<omp_get_wtime()<<endl;
}
int main(){
 #pragma omp parallel for schedule(dynamic) num_threads(2)
 for(int r=27;r<=38;r++)check(r,9*r);
}
