#include <gmpxx.h>
#include <vector>
#include <cassert>
#include <iostream>
#include <array>
#include <cmath>
#include <ctime>
using namespace std;
using Z=mpz_class;
constexpr int R=125;
using Coef=array<Z,9>;
using Circ=array<Z,R>;
using Poly=array<Z,17>;
array<Circ,9> B;
array<array<Circ,17>,9> V;
long choose[9][9];
int m,off,fac;
Coef row(int n){
  Coef r{};
  for(int h=0;h<=m;h++)for(int i=0;i<=h;i++){
    auto& w=B[m-h][n%R];
    if((m-h)%2==0) mpz_addmul_ui(r[i].get_mpz_t(),w.get_mpz_t(),choose[h][i]);
    else mpz_submul_ui(r[i].get_mpz_t(),w.get_mpz_t(),choose[h][i]);
  }
  return r;
}
void check(int i, Coef &l, Coef &c, Coef &r,Z base){
  if(!m && i<2)return;
  int shift0=max(3*1025,i);
  auto shift=[&](Coef a){
    int b=1;
    for(int j=m;j>=0;j--){a[j]*=b;b*=3;}
    for(int n=0;n<m;n++)for(int j=m;j>n;j--)mpz_addmul_ui(a[j-1].get_mpz_t(),a[j].get_mpz_t(),shift0);
    return a;
  };
  Coef x=shift(c), y=shift(l), z=shift(r), w{};
  for(int j=0;j<=m;j++){
    y[j]=(x[j]-y[j])*i; z[j]=(z[j]-x[j])*i;
    w[j]=(z[j]-y[j])*i;
  }
  for(int j=0;j<m;j++)base*=i;
  if(i>=2000){
   Z scale=1,lim=base<<54;
   for(int j=0;j<=m;j++){
    assert(abs(x[j])*scale<=lim && abs(y[j])*scale<=lim && abs(z[j])*scale<=lim && abs(w[j])*scale<=lim);
    scale*=i;
   }
  }
  // Reduce sizes at multiplication, rounding down each signed integer.
  // At most 18 products enter. Bound each error by |a|+|b|+1 after scaling.
  size_t shiftBits=max(0,(int)mpz_sizeinbase(base.get_mpz_t(),2)-320);
  for(auto a:{&x,&y,&z,&w})for(int j=0;j<=m;j++) (*a)[j]>>=shiftBits;
  Z err=0;
  if(shiftBits){
    for(auto a:{&x,&y,&z,&w})for(int j=0;j<=m;j++) err+=abs((*a)[j]);
    err+=2*(m+1);
    base>>=shiftBits; base+=1;
  }
  Poly v{};
  for(int j=0;j<=m;j++)for(int k=0;k<=m;k++){
    v[j+k]+=y[j]*z[k]-x[j]*w[k];
  }
  for(int j=0;j<=2*m;j++){
    if(v[j]<=err||(!j&&i>=2000&&((v[j]-err)<<58)<base*base)){
      cerr<<"failed "<<i<<" "<<j<<" "<<mpz_sgn(v[j].get_mpz_t())<<" "<<mpz_sizeinbase(v[j].get_mpz_t(),2)<<" "<<mpz_sizeinbase(err.get_mpz_t(),2)<<endl;
      abort();
    }
  }
}
int main(int argc,char**argv){
  assert(argc==4);
  const int r=atoi(argv[1]),reverse=atoi(argv[2]),N=atoi(argv[3]);
  assert((r==17||r==18)&&(reverse==0||reverse==1)&&N<=50000&&N>0);
  vector<int> f = r==17?vector<int>{0,1,8,40,140,364,728,1144,1430,1430,1144,728,364,140,40,8,1,0}:
   vector<int>{0,1,9,45,168,476,1035,1768,2424,2700,2438,1768,1026,476,172,45,8,1,0};
  if(reverse)for(int j=0;2*j<r;j++)swap(f[j],f[r-j]);
  off=r==17&&reverse?1:2; m=f[off]-1;
  if(!m)f[off+1]--;
  fac=1;for(int j=2;j<=m;j++)fac*=j;
  choose[0][0]=fac;
  for(int h=1;h<=m;h++)for(int i=0;i<=h;i++){
    long t=h*choose[h-1][i]+(i?choose[h-1][i-1]:0);
    assert(t%h==0); choose[h][i]=t/h;
  }
  vector<long> p(1,1),q(1);
  for(int j=1;j<r-off;j++){
    int l=p.size();p.resize(l+j);q.resize(l+j);
    int c=j%2?1:-1;
    for(int i=l-1;i>=0;i--){q[i+j]+=c*q[i]+(j*f[j+off])*p[i];p[i+j]+=c*p[i];}
  }
  assert(p.size()<=R);
  Coef l{},c{}; int step=2000;
  for(int n=0;n<=N+1;n++){
   int k=n%R;
   auto& z=B[0][k]; z=0;
   if(n==0)z=1;
   else{
    for(int j=1;j<=min(n,int(p.size()-1));j++){
      long w=q[j]-(n-j)*p[j];
      auto& a=B[0][(n-j)%R];
      if(w>0)mpz_addmul_ui(z.get_mpz_t(),a.get_mpz_t(),w);
      if(w<0)mpz_submul_ui(z.get_mpz_t(),a.get_mpz_t(),-w);
    }
    assert(z%n==0); mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),n);
    assert(z>=B[0][(n-1)%R]);
   }
   for(int h=1;h<=m;h++){
     auto& t=B[h][k];t=0;
     for(int j=-1;j<r-off;j++){
       if(!j)continue;
       int b=max(0,j),d=abs(j),ll=j+1;
       auto& a=V[h][ll][k];a=0;
       if(n<b)continue;
       int u=(n-b)%R;
       a=B[h-1][u];
       int cp=j%2?-1:1;
       if(cp<0){
         a-=V[h-1][ll][u];
         if(n>=d)a-=V[h][ll][(n-d)%R];
       }else{
         a+=V[h-1][ll][u];
         if(n>=d)a+=V[h][ll][(n-d)%R];
       }
       mpz_addmul_ui(t.get_mpz_t(),a.get_mpz_t(),f[j+off]);
     }
     assert(t%h==0);mpz_divexact_ui(t.get_mpz_t(),t.get_mpz_t(),h);
   }
   auto rr=row(n);
   if(n==step){cout<<n<<" "<<mpz_sizeinbase(B[0][k].get_mpz_t(),2)-1<<endl;step+=1+step/256;}
   if(n>=2)check(n-1,l,c,rr,B[0][(n-1)%R]);
   l.swap(c);c.swap(rr);
  }
  cerr<<r<<" "<<reverse<<" "<<N<<" passed "<<1.*clock()/CLOCKS_PER_SEC<<"s"<<endl;
}
