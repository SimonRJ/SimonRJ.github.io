// Looks for integer points for the vertices so that faces without a common vertex never meet.   g++ -O2 -std=c++17 place.cpp -o place
//   ./place 9 73 55 3 ABCE ACDE ...    vertices, seed, seconds, largest coordinate, facets
#include <bits/stdc++.h>
using namespace std; typedef long long ll; int n; ll P[12][3]; bool in[4096]; mt19937 R; double U(){return R()/4294967296.0;}
ll det(int a,int b,int c,int d){ ll x[3][3]; int q[3]={b,c,d}; for(int i=0;i<3;i++)for(int j=0;j<3;j++)x[i][j]=P[q[i]][j]-P[a][j]; return x[0][0]*(x[1][1]*x[2][2]-x[1][2]*x[2][1])-x[0][1]*(x[1][0]*x[2][2]-x[1][2]*x[2][0])+x[0][2]*(x[1][0]*x[2][1]-x[1][1]*x[2][0]); }
vector<array<int,5>> five; 
double one(const array<int,5>&f,double eps){ double l[5],mn=1e18,s=0; int pos=0,neg=0; for(int i=0;i<5;i++){ int q[4],k=0; for(int j=0;j<5;j++)if(j!=i)q[k++]=f[j]; ll d=det(q[0],q[1],q[2],q[3]); if(i&1)d=-d; l[i]=d; if(d>0)pos|=1<<f[i]; else if(d<0)neg|=1<<f[i]; else {pos|=0;} s+=fabs(l[i]); mn=min(mn,fabs(l[i])); }
  if(mn==0){ // degenerate: bad if both closed parts faces could meet; treat as bad when supports are faces
    return (in[pos]&&in[neg])?1:0; }
  return in[pos]&&in[neg]?1+ 20*mn/s:0; }
double cost(){ double c=0; for(auto&f:five)c+=one(f,0); return c; }
int main(int c,char**v){ n=atoi(v[1]); R.seed(atoi(v[2])); double T=atof(v[3]); int M=atoi(v[4]); for(int i=5;i<c;i++){int f=0;for(char*p=v[i];*p;p++)f|=1<<(*p-'A'); for(int s=f;;s=(s-1)&f){in[s]=1;if(!s)break;}}
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++)for(int e=d+1;e<n;e++)for(int g=e+1;g<n;g++)five.push_back({a,b,d,e,g});
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; double B=1e9; int found=0; map<int,int> h;
  while(el()<T){ for(int i=0;i<n;i++)for(int j=0;j<3;j++)P[i][j]=R()%(2*M+1)-(int)M; double cur=cost(); double be=cur; for(int s=0;s<60000&&cur>0;s++){ double te=2.0*pow(.05,s/60000.0); int i=R()%n; ll o[3]; memcpy(o,P[i],24); double w=M*pow(10,-1.5*U()); for(int j=0;j<3;j++){P[i][j]+=llround((U()+U()-1)*w*1.5); P[i][j]=max<ll>(-M,min<ll>(M,P[i][j]));} double e=cost(); if(e>cur&&U()>exp((cur-e)/te))memcpy(P[i],o,24); else cur=e; be=min(be,cur); }
    h[(int)be]++; if(cur==0){ ll mn=1e18; for(auto&f:five){} found++; printf("FOUND %.0fs:",el()); for(int i=0;i<n;i++)printf(" %lld,%lld,%lld",P[i][0],P[i][1],P[i][2]); puts(""); fflush(stdout); if(found>=5)break; } }
  for(auto&k:h)printf("[%d:%d] ",k.first,k.second); puts(""); }
