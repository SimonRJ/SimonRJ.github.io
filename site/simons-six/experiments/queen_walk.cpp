// Exploratory only. No assertion of mixing or independence.
#include <bits/stdc++.h>
using namespace std;
int main(){
 mt19937 rng(310094);
 for(int n:{30,60,120,240}) {
  vector<int>q(n),a(2*n),b(2*n),freq(n*n),freq2(n*n);
  uniform_int_distribution<int> draw(0,n-1);
  auto upd=[&](int i,int k){a[n+i-q[i]]+=k;b[i+q[i]]+=k;};
  for(int i=0;i<n;i++){q[i]=(2*i+1)%(n+1);if(i>=n/2)q[i]=(2*i+1)-(n+1);upd(i,1);}
  assert(*max_element(a.begin(),a.end())==1&&*max_element(b.begin(),b.end())==1);
  int T=3000,accepted=0;
  vector<double>s(4),v(4),zero(4);double cov=0;
  for(int sample=-100;sample<T;sample++){
   for(int trial=0;trial<100*n;trial++){
    int x[3]={draw(rng),draw(rng),draw(rng)},k=rng()%5?2:3;
    if(x[0]==x[1]||(k==3&&(x[0]==x[2]||x[1]==x[2])))continue;
    int y[3]={q[x[0]],q[x[1]],q[x[2]]};
    for(int i=0;i<k;i++)upd(x[i],-1);
    bool ok=true;
    for(int i=0;i<k;i++){int j=x[i];q[j]=y[(i+1)%k];upd(j,1);if(a[n+j-q[j]]>1||b[j+q[j]]>1)ok=false;}
    if(ok)accepted++;else for(int i=0;i<k;i++){upd(x[i],-1);q[x[i]]=y[i];upd(x[i],1);}
   }
   if(sample<0)continue;
   int counts[4]={};
   for(int i=0;i<n;i++){
    ((sample<T/2)?freq:freq2)[i*n+q[i]]++;
    for(int j=i+1;j<min(i+5,n);j++){
      int x=j-i,y=abs(q[i]-q[j]);assert(x!=y&&y);
      if(x>y)swap(x,y);
      if(x==1&&y==2)counts[0]++;
      if(x==1&&y==3)counts[1]++;
      if(x==2&&y==3)counts[2]++;
      if(x==1&&y==4)counts[3]++;
    }
   }
   cov+=counts[0]*counts[1];
   for(int i=0;i<4;i++){s[i]+=counts[i];v[i]+=counts[i]*counts[i];zero[i]+=counts[i]==0;}
  }
  double est=0;for(int j=0;j<n*n;j++)est+=4.*freq[j]*freq2[j]/T/T;
  cout<<"n="<<n<<" accepted="<<accepted<<" 4*split_overlap="<<4*est<<" cov="<<cov/T-s[0]*s[1]/T/T<<endl;
  for(int i=0;i<4;i++)cout<<"   mean="<<s[i]/T<<" var="<<v[i]/T-pow(s[i]/T,2)<<" zero="<<zero[i]/T<<endl;
 }
}
