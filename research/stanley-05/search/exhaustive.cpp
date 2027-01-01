// Every 2-fold acyclic complex on exactly n <= 7 vertices: does it split into rank-two intervals whose lower ends form a subcomplex?
//   g++ -O2 -std=c++17 -pthread exhaustive.cpp -o exhaustive;  ./exhaustive 7 4        (n, threads)
//   ./exhaustive 7 4 x > t3_7.txt   lists the 3-fold acyclic ones instead, for higher_k.py
// Method: choose the vertex v with the smallest link. Delta = D + v*L with D (no v) and L (the link) on the other n-1 points. L is acyclic by
// assumption, v*L is a cone, so Delta is acyclic exactly when D is (Mayer-Vietoris). All D up to symmetry and all labelled L inside D are run through.
// Homology is computed modulo 1000003. All complexes this small have no torsion at that prime, so this is homology over Q; a complex that is
// acyclic over any other field is also acyclic over Q.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std; typedef unsigned long long u64; typedef long long ll; const ll P=1000003;
int m; // points of D
ll pw(ll a,ll e){ll r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
int rnk(vector<vector<ll>>&M){int r=0;if(M.empty())return 0;int w=M[0].size();for(int c=0;c<w&&r<(int)M.size();c++){int k=r;while(k<(int)M.size()&&!M[k][c])k++;if(k==(int)M.size())continue;swap(M[k],M[r]);ll v=pw(M[r][c],P-2);for(int i=r+1;i<(int)M.size();i++)if(M[i][c]){ll t=M[i][c]*v%P;for(int j=c;j<w;j++)M[i][j]=((M[i][j]-t*M[r][j])%P+P)%P;}r++;}return r;}
// S: bit f set iff face f in complex; n points
bool has(const u64*S,int f){return S[f>>6]>>(f&63)&1;}
int euler(u64 S){int e=0;u64 t=S;while(t){int f=__builtin_ctzll(t);t&=t-1;e+=__builtin_popcount(f)&1?-1:1;}return e;}
bool acyc(u64 S){ if(!S||euler(S))return false; vector<int> L[8]; u64 t=S; int idx[64]; while(t){int f=__builtin_ctzll(t);t&=t-1;int k=__builtin_popcount(f);idx[f]=L[k].size();L[k].push_back(f);} int rk[9]={0}; for(int k=1;k<8;k++)if(L[k].size()){vector<vector<ll>>M(L[k].size(),vector<ll>(L[k-1].size(),0));for(size_t i=0;i<L[k].size();i++){int f=L[k][i],s=0;for(int b=0;b<6;b++)if(f>>b&1){M[i][idx[f^(1<<b)]]=s?P-1:1;s^=1;}}rk[k]=rnk(M);} for(int k=0;k<8;k++)if((int)L[k].size()!=rk[k]+rk[k+1])return false; return true;}
u64 linkOf(u64 S,int w){u64 r=0,t=S;while(t){int f=__builtin_ctzll(t);t&=t-1;if(f>>w&1)r|=1ull<<(f^(1<<w));}return r;}
int N; // full
struct Split{ // exact cover by blocks, bottoms closed
  vector<int> F; 
};
// face sets of Delta as 128-bit: faces 0..127
struct Cx{ bitset<128> b; };
mt19937 rng(1);
// randomized exact search with node limit; returns 1 yes,0 no,-1 limit
int solve(const bitset<128>&S,int n,long limit,mt19937&R,bool closed){
  vector<int> F; for(int f=0;f<(1<<n);f++)if(S[f])F.push_back(f);
  struct B{int f[4];}; vector<B> bl; static thread_local vector<int> at[128]; for(auto&a:at)a.clear();
  for(int f:F)for(int a=0;a<n;a++)if(!(f>>a&1)&&S[f|1<<a])for(int b=a+1;b<n;b++)if(!(f>>b&1)&&S[f|1<<b]&&S[f|1<<a|1<<b]){int i=bl.size();bl.push_back({{f,f|1<<a,f|1<<b,f|1<<a|1<<b}});for(int q:bl.back().f)at[q].push_back(i);}
  int nb=bl.size(); vector<char> alive(nb,1),role(128,0),done(128,0); vector<int> cnt(128,0); for(int f:F)cnt[f]=at[f].size(); vector<pair<int,int>> tr; vector<int> q; long nodes=0;
  function<bool(int)> kill; function<bool(int,int)> setR;
  kill=[&](int i){ if(!alive[i])return true; alive[i]=0; tr.push_back({0,i}); for(int f:bl[i].f){cnt[f]--; if(!done[f]){ if(!cnt[f])return false; q.push_back(f);} } return true; };
  setR=[&](int f,int r){ if(!closed||role[f]==r)return true; if(role[f])return false; role[f]=r; tr.push_back({1,f}); for(int i:at[f])if(alive[i]&&((bl[i].f[0]==f)!=(r==1)))if(!kill(i))return false; for(int b=0;b<n;b++){ if(r==1){ if(f>>b&1)if(!setR(f^(1<<b),1))return false; } else if(!(f>>b&1)&&S[f|1<<b])if(!setR(f|1<<b,2))return false; } return true; };
  auto choose=[&](int i){ for(int f:bl[i].f){ if(done[f])return false; done[f]=1; tr.push_back({2,f}); } for(int k=0;k<4;k++){ if(!setR(bl[i].f[k],k?2:1))return false; for(int j:at[bl[i].f[k]])if(j!=i&&alive[j])if(!kill(j))return false; } return true; };
  auto prop=[&](){ while(q.size()){ int f=q.back(); q.pop_back(); if(done[f])continue; int c=0,l=-1,bs=0; for(int i:at[f])if(alive[i]){c++;l=i;bs+=bl[i].f[0]==f;} if(!c)return false; if(c==1){if(!choose(l))return false;} else if(closed){ if(bs==c){if(!setR(f,1))return false;} else if(!bs){if(!setR(f,2))return false;} } } return true; };
  auto undo=[&](size_t m){ while(tr.size()>m){ auto [t,i]=tr.back(); tr.pop_back(); if(t==0){alive[i]=1;for(int f:bl[i].f)cnt[f]++;} else if(t==1)role[i]=0; else done[i]=0; } q.clear(); };
  function<int()> go=[&]()->int{ if(++nodes>limit)return -1; int b=-1,bv=1e9; for(int f:F)if(!done[f]){int k=__builtin_popcount(f),v=k<2?k:10+cnt[f];if(v<bv){bv=v;b=f;}} if(b<0)return 1; vector<int> l; for(int i:at[b])if(alive[i])l.push_back(i); shuffle(l.begin(),l.end(),R); size_t m=tr.size(); for(int i:l){ q.clear(); if(choose(i)&&prop()){int r=go();if(r)return r;} undo(m);} return 0; };
  for(int f:F)if(at[f].empty())return 0; q=F; if(!prop())return 0; return go();
}
int main(int c,char**v){ int n=atoi(v[1]); m=n-1; int T=atoi(v[2]); int M=1<<m; u64 full=M==64?~0ull:((1ull<<M)-1);
  // all labelled complexes on m points: antitone families, built point by point: S = (A, B) with B subset of A
  vector<u64> C={0,1}; for(int k=0;k<m;k++){ vector<u64> D; int h=1<<k; for(u64 A:C)for(u64 B:C)if((B&~A)==0)D.push_back(A|(h<64?B<<h:0)); C=D; }
  fprintf(stderr,"labelled complexes on %d points: %zu\n",m,C.size());
  // acyclic ones, via orbit representatives
  vector<vector<int>> perm; vector<int> p(m); iota(p.begin(),p.end(),0); do{ vector<int> t(M); for(int f=0;f<M;f++){int g=0;for(int b=0;b<m;b++)if(f>>b&1)g|=1<<p[b];t[f]=g;} perm.push_back(t);}while(next_permutation(p.begin(),p.end()));
  unordered_set<u64> seen; vector<u64> rep,lab; seen.reserve(C.size()); 
  for(u64 S:C){ if(!S||euler(S))continue; if(seen.count(S))continue; vector<u64> orb; for(auto&t:perm){u64 r=0,x=S;while(x){int f=__builtin_ctzll(x);x&=x-1;r|=1ull<<t[f];}orb.push_back(r);} sort(orb.begin(),orb.end());orb.erase(unique(orb.begin(),orb.end()),orb.end()); for(u64 x:orb)seen.insert(x); if(acyc(S)){rep.push_back(S);for(u64 x:orb)lab.push_back(x);} }
  fprintf(stderr,"acyclic: %zu types, %zu labelled\n",rep.size(),lab.size());
  unordered_set<u64> ac(lab.begin(),lab.end()); // acyclic test on m points
  auto key=[&](u64 S){ u64 k=0; for(int w=0;w<m;w++)k=k*64+(euler(linkOf(S,w))+32); return k; };
  unordered_map<u64,vector<u64>> by; for(u64 x:lab)by[key(x)].push_back(x);
  atomic<size_t> nx(0); atomic<long> total(0),bad(0),lim(0),cand(0); mutex mu; vector<thread> th; map<vector<int>,long> hist;
  for(int z=0;z<T;z++)th.emplace_back([&,z]{ mt19937 R(z+7); size_t i; while((i=nx++)<rep.size()){ u64 D=rep[i]; bool all=true; for(int w=0;w<m;w++)if(!(D>>(1<<w)&1))all=false; if(!all)continue; int dl=0; auto&G=by[key(D)]; for(u64 L:G)if((L&~D)==0){ cand++; 
      // v has the smallest link, by number of faces
      int sz=__builtin_popcountll(L); bool ok=true; bitset<128> S; for(int f=0;f<M;f++){if(D>>f&1)S[f]=1;if(L>>f&1)S[f|M]=1;}
      for(int w=0;w<m&&ok;w++){ // link of w in Delta, as a complex on the m points with v in place of w
        u64 K=0; u64 t=linkOf(D,w); K=t; u64 l=linkOf(L,w); u64 x=l; while(x){int f=__builtin_ctzll(x);x&=x-1;K|=1ull<<(f|1<<w);} if(L>>(1<<w)&1){} if(__builtin_popcountll(K)<sz)ok=false; else if(!ac.count(K))ok=false; }
      if(!ok)continue; total++; if(c>3){ bool t3=true; for(int a=0;a<n&&t3;a++)for(int b=a+1;b<n&&t3;b++){int E=1<<a|1<<b; if(!S[E])continue; u64 K=0; for(int f=0;f<2*M;f++)if(S[f]&&(f&E)==E){ int g=f^E,h=0,q=0; for(int x=0;x<n;x++)if(x!=a&&x!=b){ if(g>>x&1)h|=1<<q; q++; } K|=1ull<<h; } if(!acyc(K))t3=false; } if(t3){ lock_guard<mutex> g(mu); printf("T"); for(int f=0;f<2*M;f++)if(S[f]){bool fac=true;for(int b=0;b<n;b++)if(!(f>>b&1)&&S[f|1<<b])fac=false;if(fac){printf(" ");for(int b=0;b<n;b++)if(f>>b&1)printf("%d",b+1);}} printf("\n"); } continue; } int r=-1; for(int a=0;a<3&&r<0;a++)r=solve(S,n,200,R,true); if(r<0)r=solve(S,n,20000000,R,true); if(r<=0){ lock_guard<mutex> g(mu); (r?lim:bad)++; printf("%s",r?"LIMIT":"NOSPLIT"); for(int f=0;f<2*M;f++)if(S[f]){bool fac=true;for(int b=0;b<n;b++)if(!(f>>b&1)&&S[f|1<<b])fac=false;if(fac){printf(" ");for(int b=0;b<n;b++)if(f>>b&1)printf("%d",b+1);}} printf("\n"); fflush(stdout);} } } });
  for(auto&t:th)t.join(); printf("n=%d pairs %ld, 2-fold acyclic (with repeats) %ld, without splitting %ld, undecided %ld\n",n,cand.load(),total.load(),bad.load(),lim.load()); }
