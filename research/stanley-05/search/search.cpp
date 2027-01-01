// Random search for complexes that are 2-fold acyclic (they collapse, and so do their vertex links) and in which every edge lies in an
// empty triangle. By the lemma in Missing.lean they are counterexamples.   g++ -O2 -std=c++17 search.cpp -o search
//   MX=100 ./search 9 3 60 1.2 4 4 ABCE ACDE ...    vertices, seed, seconds, temperature, weight for "is a 3-ball" (0: any complex),
//   weight for edges in no empty triangle, facets to start from. HIT lines are examples with at most MX faces.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI; 
int n; mt19937 R; int rnd(int k){return R()%k;} double U(){return R()/4294967296.0;}
struct Cx{ VI fac; VI F; vector<char> in; };
#define PC __builtin_popcount
Cx make(const VI&fac){ Cx c; c.fac=fac; c.in.assign(1<<n,0); for(int f:fac)for(int s=f;;s=(s-1)&f){ if(!c.in[s]){c.in[s]=1;c.F.push_back(s);} if(!s)break; } VI g; for(int f:c.fac){bool m=true;for(int b=0;b<n;b++)if(!(f>>b&1)&&c.in[f|1<<b])m=false;if(m)g.push_back(f);} sort(g.begin(),g.end());g.erase(unique(g.begin(),g.end()),g.end());c.fac=g; return c; }
bool collapse(const VI&F){ static vector<char> in(1<<14),dg(1<<14); for(int f:F)in[f]=1,dg[f]=0; for(int f:F)for(int b=f;b;b&=b-1)dg[f^(b&-b)]++; VI st; int left=F.size(); for(int f:F)if(dg[f]==1)st.push_back(f);
  while(st.size()){ int i=rnd(st.size()); swap(st[i],st.back()); int f=st.back(); st.pop_back(); if(!in[f]||dg[f]!=1)continue; int t=-1; for(int b=0;b<n;b++)if(!(f>>b&1)&&in[f|1<<b]){t=f|1<<b;break;} if(t<0||dg[t])continue; in[f]=in[t]=0; left-=2; for(int x:{f,t})for(int b=x;b;b&=b-1){int g=x^(b&-b); if(in[g]){ if(--dg[g]==1)st.push_back(g);} } for(int b=t;b;b&=b-1){int g=t^(b&-b); if(in[g]&&!dg[g])for(int c=g;c;c&=c-1){int h=g^(c&-c);if(in[h]&&dg[h]==1)st.push_back(h);}} }
  for(int f:F)in[f]=0; return !left; }
bool two(const Cx&c){ for(int v=0;v<n;v++)if(c.in[1<<v]){ VI L; int e=0; for(int f:c.F)if(f>>v&1){L.push_back(f^(1<<v)); e+=PC(f)&1?1:-1;} if(e)return false; if(!collapse(L))return false; } return collapse(c.F)||collapse(c.F); }
int excess(const Cx&c,bool links){ static vector<int> d(1<<14); int e=0; VI t; for(int f:c.F)if(PC(f)==4)for(int b=f;b;b&=b-1){int g=f^(b&-b);if(!d[g]++)t.push_back(g);} for(int g:t){e+=max(0,d[g]-2);d[g]=0;} if(links)for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int E=1<<a|1<<b; if(!c.in[E])continue; // link connected
    int par[16];iota(par,par+16,0); function<int(int)> fd=[&](int x){return par[x]==x?x:par[x]=fd(par[x]);}; int comp=0; for(int v=0;v<n;v++)if(!(E>>v&1)&&c.in[E|1<<v])comp++; for(int v=0;v<n;v++)for(int w=v+1;w<n;w++)if(!(E>>v&1)&&!(E>>w&1)&&c.in[E|1<<v|1<<w]){int x=fd(v),y=fd(w);if(x!=y){par[x]=y;comp--;}} if(comp>1)e+=comp-1; } return e; }
string show(const Cx&c){string s;for(int f:c.fac){for(int b=0;b<n;b++)if(f>>b&1)s+=char('A'+b);s+=' ';}return s;}
int parse(string t){int f=0;for(char c:t)f|=1<<(c-'A');return f;}
VI mutate(const Cx&c){ VI F=c.fac; double r=U(); int k=F.size(); auto tri=[&](){ while(true){int f=c.F[rnd(c.F.size())]; if(PC(f)==3)return f;} };
  if(r<.3){ int i=rnd(k); F.erase(F.begin()+i); if(U()<.25&&F.size())F.erase(F.begin()+rnd(F.size())); return F; }
  if(r<.55){ int t=tri(),v=rnd(n); if(t>>v&1)return {}; F.push_back(t|1<<v); return F; }
  if(r<.72){ int i=rnd(k); F.erase(F.begin()+i); int t=tri(),v=rnd(n); if(t>>v&1)return {}; F.push_back(t|1<<v); return F; }
  if(r<.77){ int a=rnd(n),b=rnd(n); if(a==b||!c.in[1<<a]||!c.in[1<<b])return {}; VI G; for(int f:F)G.push_back(f>>b&1?((f^(1<<b))|1<<a):f); return G; }
  if(r<.92){ int f=F[rnd(k)],g=F[rnd(k)],h=f&g; if(PC(f)!=4||PC(g)!=4)return {}; if(PC(h)==3){ int e=(f|g)^h; VI G; for(int x:F){ if(x!=f&&x!=g)G.push_back(x);} for(int b=h;b;b&=b-1)G.push_back(e|(h^(b&-b))); return G; } if(PC(h)==2){ VI T,G; int un=0; for(int x:F)if((x&h)==h){T.push_back(x);un|=x;}else G.push_back(x); if(T.size()==3&&PC(un)==5){ for(int b=h;b;b&=b-1)G.push_back((un^h)|(b&-b)); return G; } } return {}; }
  // split vertex a into a and an unused w
  VI fr; for(int v=0;v<n;v++)if(!c.in[1<<v])fr.push_back(v); if(fr.empty())return {}; int a=rnd(n),w=fr[0],z=rnd(n); if(!c.in[1<<a])return {}; VI G; for(int f:F)G.push_back((f>>a&1)&&((f>>z&1)||U()<.3)?((f^(1<<a))|1<<w):f); int t=tri(); if(U()<.5&&t>>a&1)G.push_back(t|1<<w); return G; }

int badE(const Cx&c){ int k=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int E=1<<a|1<<b; if(!c.in[E])continue; bool ok=false; for(int x=0;x<n&&!ok;x++)if(!(E>>x&1)&&c.in[1<<a|1<<x]&&c.in[1<<b|1<<x]&&!c.in[E|1<<x])ok=true; k+=!ok;} return k; }
int main(int c,char**v){ n=atoi(v[1]); R.seed(atoi(v[2])); double T=atof(v[3]),Te=atof(v[4]),W=atof(v[5]),W2=atof(v[6]); int cap=atoi(getenv("MX")); VI F; for(int i=7;i<c;i++)F.push_back(parse(v[i])); auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 Cx S=make(F); assert(two(S)); auto en=[&](const Cx&x){ return (W>0?W*excess(x,true):0)+W2*badE(x)+x.F.size()*.25; }; double cur=en(S); long steps=0,acc=0; map<int,int> h; set<string> seen;
 while(el()<T){ steps++; VI G=mutate(S); if(G.empty())continue; Cx N=make(G); int all=0,tr=0; for(int a=0;a<n;a++)all+=N.in[1<<a]; for(int f:N.F)tr+=PC(f)==3; if(all<n-(W>0?0:1)||tr<6)continue; double e=en(N); double te=Te*(1+.8*sin(el()*.7)); if(e>cur&&U()>exp((cur-e)/te))continue; if(!two(N))continue; S=N; cur=e; acc++; if(!badE(S)&&(W==0||!excess(S,true))){ int k=S.F.size(); h[k]++; if(k<=cap&&seen.size()<4000&&seen.insert(show(S)).second){printf("HIT %d facets %zu: %s\n",k,S.fac.size(),show(S).c_str()); fflush(stdout);} } }
 printf("end %s steps %ld acc %ld:",v[2],steps,acc); for(auto&x:h)printf(" [%d:%d]",x.first,x.second); puts(""); }
