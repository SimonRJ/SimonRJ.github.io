// Counts negative and zero entries of the hook row (n-a,1^a) of the S_n character table,
// using chi(mu) = [t^a] prod_i (1-(-t)^{mu_i}) / (1+t)  (hook generating function).
// Enumerates partitions as (parts >= 2, descending) + f ones; with f ones the value is
// [t^a] P(t) (1+t)^{f-1}, P = prod over parts>=2, and for f = 0 it is [t^a] P(t)/(1+t).
// Usage: hookrow n a
#include <bits/stdc++.h>
using namespace std; typedef __int128 I;
int n,a; vector<vector<I>> binom; // binom[f][k]
struct Acc{long long neg=0,zer=0,tot=0;};
void dfs(int s,int maxp,vector<I>&P,Acc&A){
  // leaf: current parts >=2 sum s, f = n-s ones
  int f=n-s; I v=0;
  if(f>=1){ for(int j=0;j<=a;j++){ int k=a-j; if(k<=f-1 && P[j]!=0) v+=P[j]*binom[f-1][k]; } }
  else { for(int j=0;j<=a;j++){ if(P[j]!=0) v+= ((a-j)&1)? -P[j]:P[j]; } }
  if(v<0)A.neg++; else if(v==0)A.zer++; A.tot++;
  for(int k=min(maxp,n-s);k>=2;k--){
    vector<I> Q(P); // multiply by (1-(-t)^k) = 1 - (-1)^k t^k
    I c = (k&1)? 1 : -1; // -(-1)^k
    for(int j=a;j>=k;j--) Q[j]+= c*P[j-k];
    dfs(s+k,k,Q,A);
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); a=atoi(argv[2]);
  binom.assign(n+1,vector<I>(n+1,0));
  for(int i=0;i<=n;i++){binom[i][0]=1;for(int k=1;k<=i;k++)binom[i][k]=binom[i-1][k-1]+(k<=i-1?binom[i-1][k]:0);}
  // parallel over the largest part >= 2 (and the all-ones partition)
  vector<int> firsts; for(int k=n;k>=2;k--) firsts.push_back(k);
  int T=thread::hardware_concurrency(); vector<Acc> acc(T); atomic<int> idx(0);
  vector<thread> th;
  for(int w=0;w<T;w++) th.emplace_back([&,w]{ while(true){int i=idx++; if(i>=(int)firsts.size())break; int k=firsts[i];
      vector<I> P(a+1,0); P[0]=1; I c=(k&1)?1:-1; if(k<=a)P[k]+=c; 
      // dfs from s=k with maxp=k (leaf counted inside)
      dfs(k,k,P,acc[w]); }});
  for(auto&t:th)t.join();
  Acc A; for(auto&x:acc){A.neg+=x.neg;A.zer+=x.zer;A.tot+=x.tot;}
  // all-ones partition: chi = binom(n-1,a) > 0
  A.tot++;
  // p(n) and q(n) (self-conjugate = distinct odd parts)
  vector<long long> p(n+1,0),q(n+1,0); p[0]=1; for(int k=1;k<=n;k++) for(int s=k;s<=n;s++) p[s]+=p[s-k];
  q[0]=1; for(int k=1;k<=n;k+=2) for(int s=n;s>=k;s--) q[s]+=q[s-k];
  long long r=(p[n]-q[n])/2;
  printf("n=%d a=%d p=%lld counted=%lld q=%lld r=%lld neg=%lld zero=%lld excess=%lld negshare=%.6f signshare=%.6f\n",
    n,a,p[n],A.tot,q[n],r,A.neg,A.zer,A.neg-r,(double)A.neg/p[n],(double)r/p[n]);
}
