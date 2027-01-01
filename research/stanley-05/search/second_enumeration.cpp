// independent enumeration: Delta on exactly n vertices = D u v*L, v = ANY vertex (no smallest-link rule). prints each Delta up to isomorphism.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef long long ll; const ll P=32003;
int m; 
int rk(vector<vector<ll>> A){int r=0,h=A.size(),w=h?A[0].size():0;for(int c=0;c<w&&r<h;c++){int k=r;while(k<h&&!A[k][c])k++;if(k==h)continue;swap(A[k],A[r]);ll inv=1,b=A[r][c],e=P-2;for(;e;e>>=1,b=b*b%P)if(e&1)inv=inv*b%P;for(int i=r+1;i<h;i++)if(A[i][c]){ll t=A[i][c]*inv%P;for(int j=c;j<w;j++)A[i][j]=(A[i][j]+(P-t)*A[r][j])%P;}r++;}return r;}
bool acy(u S){ if(S==0)return false; vector<int> F[8]; map<int,int> id; int e=0; for(int f=0;f<(1<<m);f++)if(S>>f&1){int c=__builtin_popcount(f);id[f]=F[c].size();F[c].push_back(f);e+=c%2?1:-1;} if(e)return false; int r[9]={0}; for(int c=1;c<=m;c++)if(F[c].size()){vector<vector<ll>>A(F[c].size(),vector<ll>(F[c-1].size()));for(size_t i=0;i<F[c].size();i++){int s=0;for(int b=m-1;b>=0;b--)if(F[c][i]>>b&1){A[i][id[F[c][i]^(1<<b)]]=s%2?P-1:1;s++;}}r[c]=rk(A);} for(int c=0;c<=m;c++)if((int)F[c].size()!=r[c]+r[c+1])return false; return true;}
u low(int b){u r=0;for(int f=0;f<(1<<m);f++)if(!(f>>b&1))r|=1ull<<f;return r;}
int main(int c,char**a){int n=atoi(a[1]);m=n-1; int T=4;
 // labelled complexes on m points, by testing monotone extension over the last point
 vector<u> C={0,1}; for(int k=0;k<m;k++){vector<u>D;for(u A:C)for(u B:C)if(!(B&~A))D.push_back(A|(B<<(1<<k)));C.swap(D);}
 vector<char> ok(C.size()); {vector<thread> t;for(int z=0;z<T;z++)t.emplace_back([&,z]{for(size_t i=z;i<C.size();i+=T)ok[i]=acy(C[i]);});for(auto&x:t)x.join();}
 vector<u> L;for(size_t i=0;i<C.size();i++)if(ok[i])L.push_back(C[i]); sort(L.begin(),L.end()); unordered_set<u> H(L.begin(),L.end());
 u pts=0;for(int b=0;b<m;b++)pts|=1ull<<(1<<b); vector<u> lo(m);for(int b=0;b<m;b++)lo[b]=low(b);
 auto lk=[&](u S,int b){return (S>>(1<<b))&lo[b];};
 vector<vector<int>> pm;{vector<int>p(m);iota(p.begin(),p.end(),0);do{vector<int>t(1<<m);for(int f=0;f<(1<<m);f++)for(int b=0;b<m;b++)if(f>>b&1)t[f]|=1<<p[b];pm.push_back(t);}while(next_permutation(p.begin(),p.end()));}
 vector<u> rep;{unordered_set<u> seen;for(u S:L)if((S&pts)==pts&&!seen.count(S)){rep.push_back(S);for(auto&t:pm){u r=0;for(u x=S;x;x&=x-1)r|=1ull<<t[__builtin_ctzll(x)];seen.insert(r);}}}
 fprintf(stderr,"n=%d labelled %zu acyclic %zu types of D %zu\n",n,C.size(),L.size(),rep.size());
 atomic<size_t> nx(0); mutex mu; atomic<long> tot(0); vector<thread> t; for(int z=0;z<T;z++)t.emplace_back([&]{size_t i;while((i=nx++)<rep.size()){u D=rep[i];
   // automorphisms of D cut the repeats
   vector<int> au;for(size_t j=0;j<pm.size();j++){u r=0;for(u x=D;x;x&=x-1)r|=1ull<<pm[j][__builtin_ctzll(x)];if(r==D)au.push_back(j);}
   string out;for(u l:L)if(!(l&~D)){bool g=true;for(int b=0;b<m&&g;b++){u K=lk(D,b)|(lk(l,b)<<(1<<b));if(!H.count(K))g=false;} if(!g)continue;
     if(au.size()>1){bool mn=true;for(int j:au){u r=0;for(u x=l;x;x&=x-1)r|=1ull<<pm[j][__builtin_ctzll(x)];if(r<l){mn=false;break;}}if(!mn)continue;}
     tot++;char s[64];snprintf(s,64,"%llx %llx\n",D,l);out+=s;}
   lock_guard<mutex> q(mu);fputs(out.c_str(),stdout);}});for(auto&x:t)x.join(); fprintf(stderr,"2-fold acyclic (D,L) pairs %ld\n",(long)tot);}
