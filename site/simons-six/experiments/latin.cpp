#include<bits/stdc++.h>
using namespace std;
int a[3][300][300];
mt19937 rng(31995);
int n;
int rnd(){return rng()%n;}
void setentry(int i,int j,int k,int b){
a[b][i][j]=k;a[(b+1)%3][j][k]=i;a[(b+2)%3][k][i]=j;
}
void move1(){
 int b=rng()%3,i=rnd(),h=rnd(),s=rnd(),j=s;
 if(h==i)return;
 vector<int> js;
 do{js.push_back(j);j=a[(b+2)%3][a[b][i][j]][h];}while(j!=s);
 for(int t:js){
 int k=a[b][i][t],l=a[b][h][t];
 setentry(i,t,l,b);setentry(h,t,k,b);}
}
void start(){
 vector<vector<int>>free(n); for(auto &row:free){row.resize(n);iota(row.begin(),row.end(),0);}
 for(int r=0;r<n;r++){
  vector<int>p(n,-1),vis(n,-1);
  for(auto &row:free)shuffle(row.begin(),row.end(),rng);
  for(int c=0;c<n;c++){
   function<bool(int)> aug=[&](int j){if(vis[j]==c)return false;vis[j]=c;for(int k:free[j])if(p[k]<0||aug(p[k])){p[k]=j;return true;}return false;};assert(aug(c));
  }
  for(int k=0;k<n;k++){int j=p[k];setentry(r,j,k,0);free[j].erase(find(free[j].begin(),free[j].end(),k));}
 }
}
int main(){
 for(int sz:{30,31,60,61,100,101,160,161}){
 n=sz;start();
 int cnt=n>105?400:1000;double sums[6]={};
 for(int z=0;z<cnt;z++){
 for(int i=0;i<(z?4*n:80*n);i++)move1();
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){int k=a[0][i][j];assert(a[1][j][k]==i&&a[2][k][i]==j);}
 vector<int>p(n),d(n);iota(p.begin(),p.end(),0);function<int(int)>root=[&](int i){return p[i]==i?i:p[i]=root(p[i]);};
 for(int i=0;i<n;i++)for(int h=0;h<i;h++){
 int j=0,k=0;do{j=a[2][a[0][i][j]][h];k++;}while(j);
 if(k==n){d[i]++;d[h]++;p[root(i)]=root(h);}
 }
 vector<int>g(n);
 for(int i=0;i<n;i++)g[root(i)]++;
 sort(g.rbegin(),g.rend());
 for(int t=0;t<3;t++)sums[t]+=double(g[t])/n;
 sums[3]+=double(accumulate(d.begin(),d.end(),0))/n;
 sums[4]+=double(count(d.begin(),d.end(),0))/n;
 }
 cout<<n<<" "<<cnt;for(int t=0;t<5;t++)cout<<" "<<sums[t]/cnt;cout<<endl;
 }
}
