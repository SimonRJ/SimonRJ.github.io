#include<bits/stdc++.h>
using namespace std;
int n,N,cols[32];
long long counts[16],sums[4],var[4];
long long hits[32][32];
void place(int r,int c,int l,int h,int x,int y,int z,int t){
 if(r==n){for(int i=0;i<n;i++){hits[i][cols[i]]++; if(n%2==0)hits[i][n-1-cols[i]]++;} counts[(x>0)+2*(y>0)+4*(z>0)+8*(t>0)]++;int a[]={x,y,z,t};for(int i=0;i<4;i++){sums[i]+=a[i];var[i]+=a[i]*a[i];}return;}
 int b=N&~(c|l|h);
 if(!r&&n%2==0)b&=(1<<(n/2))-1;
 while(b){
 int e=b&-b;b-=e;int j=cols[r]=__builtin_ctz(e);
 int a1=r>=1?abs(j-cols[r-1]):0,a2=r>=2?abs(j-cols[r-2]):0,a3=r>=3?abs(j-cols[r-3]):0,a4=r>=4?abs(j-cols[r-4]):0;
 place(r+1,c|e,(l|e)<<1,(h|e)>>1,x+(a1==2)+(a2==1),y+(a1==3)+(a3==1),z+(a2==3)+(a3==2),t+(a1==4)+(a4==1));}}
int main(){
for(n=8;n<=16;n++){
 memset(hits,0,sizeof hits); N=(1<<n)-1;memset(counts,0,sizeof counts);memset(sums,0,sizeof sums);memset(var,0,sizeof var);place(0,0,0,0,0,0,0,0);
 double m=accumulate(counts,counts+16,0LL);
 long long all=m*(n%2?1:2); double ss=0; for(auto &row:hits)for(auto f:row)ss+=pow(double(f)/all,2);cout<<n<<" "<<all<<" 4overlap "<<4*ss;for(int i=0;i<4;i++){
 long long cnt=0;for(int j=0;j<16;j++)if(!(j&(1<<i)))cnt+=counts[j];
 cout<<"  "<<cnt/m<<" E "<<sums[i]/m<<" V "<<var[i]/m-pow(sums[i]/m,2);
 }cout<<" both "<<(counts[0]+counts[4]+counts[8]+counts[12])/m<<endl;
}}
