// For each n, computes the full character table of S_n column by column
// (Murnaghan-Nakayama, beta-set rim-hook removal) and for every row lambda
// counts the classes where chi^lambda < 0 and = 0.
// Output: per n, the max negative count and max zero count with maximizers.
// Usage: rowfrac N [dumpdir]
#include <bits/stdc++.h>
using namespace std;
typedef __int128 I;
typedef vector<int> P;
int N;
vector<vector<P>> parts;               // parts[t] = partitions of t
vector<unordered_map<string,int>> idx;
string key(const P&p){return string(p.begin(),p.end());}
// hooks[t][m] : CSR list for lambda in parts[t]: start offsets, (target idx, sign)
struct H{vector<int> off; vector<int> tgt; vector<signed char> sg;};
vector<vector<H>> hooks;
void genparts(int t,int maxp,P&cur,vector<P>&out){
  if(t==0){out.push_back(cur);return;}
  for(int m=min(t,maxp);m>=1;m--){cur.push_back(m);genparts(t-m,m,cur,out);cur.pop_back();}
}
struct Acc{vector<long long> neg,zer; long long cols=0;};
vector<Acc> accs;
void dfs(int s,int last,const vector<I>&f,Acc&A){
  if(s==N){
    for(size_t i=0;i<f.size();i++){ if(f[i]<0)A.neg[i]++; else if(f[i]==0)A.zer[i]++; }
    A.cols++; return;
  }
  for(int m=min(last,N-s);m>=1;m--){
    int t=s+m; const H&h=hooks[t][m];
    vector<I> g(parts[t].size());
    for(size_t i=0;i<g.size();i++){
      I v=0; for(int k=h.off[i];k<h.off[i+1];k++) v+= h.sg[k]>0? f[h.tgt[k]] : -f[h.tgt[k]];
      g[i]=v;
    }
    dfs(t,m,g,A);
  }
}
string show(const P&p){
  // compact: exponent notation e.g. 5^2 3 1^4
  string r; size_t i=0;
  while(i<p.size()){size_t j=i;while(j<p.size()&&p[j]==p[i])j++;
    if(!r.empty())r+=" "; r+=to_string(p[i]); if(j-i>1) r+="^"+to_string(j-i); i=j;}
  return r.empty()?"empty":r;
}
int main(int argc,char**argv){
  N=atoi(argv[1]); const char* dump= argc>2?argv[2]:nullptr;
  parts.resize(N+1); idx.resize(N+1); hooks.assign(N+1,vector<H>(N+1));
  for(int t=0;t<=N;t++){P c;genparts(t,t,c,parts[t]);for(size_t i=0;i<parts[t].size();i++)idx[t][key(parts[t][i])]=i;}
  for(int t=1;t<=N;t++){
    vector<vector<tuple<int,int,int>>> lists(N+1);
    for(int m=1;m<=t;m++){hooks[t][m].off.assign(1,0);}
    for(size_t i=0;i<parts[t].size();i++){
      const P&l=parts[t][i]; int L=l.size(); vector<int> b(L);
      for(int j=0;j<L;j++) b[j]=l[j]+(L-1-j);
      set<int> bs(b.begin(),b.end());
      vector<vector<pair<int,int>>> per(t+1);
      for(int j=0;j<L;j++) for(int m=1;m<=b[j];m++){
        int nb=b[j]-m; if(bs.count(nb)) continue;
        int between=0; for(int x:b) if(x>nb&&x<b[j]) between++;
        vector<int> c=b; c[j]=nb; sort(c.rbegin(),c.rend());
        P q; for(int k=0;k<L;k++){int v=c[k]-(L-1-k); if(v>0)q.push_back(v);}
        per[m].push_back({idx[t-m][key(q)], (between%2)?-1:1});
      }
      for(int m=1;m<=t;m++){H&h=hooks[t][m]; for(auto&pr:per[m]){h.tgt.push_back(pr.first);h.sg.push_back(pr.second);} h.off.push_back(h.tgt.size());}
    }
  }
  size_t R=parts[N].size();
  // parallel over first part
  int T=thread::hardware_concurrency(); accs.assign(T,Acc());
  for(auto&a:accs){a.neg.assign(R,0);a.zer.assign(R,0);}
  atomic<int> next(N);
  vector<thread> th;
  for(int w=0;w<T;w++) th.emplace_back([&,w]{
    vector<I> f0(1,1);
    while(true){int m=next--; if(m<1)break;
      const H&h=hooks[m][m]; vector<I> g(parts[m].size());
      for(size_t i=0;i<g.size();i++){I v=0;for(int k=h.off[i];k<h.off[i+1];k++) v+=h.sg[k]>0?f0[h.tgt[k]]:-f0[h.tgt[k]]; g[i]=v;}
      dfs(m,m,g,accs[w]);}
  });
  for(auto&t:th)t.join();
  vector<long long> neg(R,0),zer(R,0); long long cols=0;
  for(auto&a:accs){cols+=a.cols;for(size_t i=0;i<R;i++){neg[i]+=a.neg[i];zer[i]+=a.zer[i];}}
  if(cols!=(long long)R){fprintf(stderr,"column count mismatch\n");return 1;}
  long long mn=*max_element(neg.begin(),neg.end()), mz=*max_element(zer.begin(),zer.end());
  string an,az; int cn=0,cz=0;
  for(size_t i=0;i<R;i++){ if(neg[i]==mn){cn++; if(an.size()<200){if(!an.empty())an+=" | "; an+=show(parts[N][i]);}}
                           if(zer[i]==mz){cz++; if(az.size()<200){if(!az.empty())az+=" | "; az+=show(parts[N][i]);}} }
  // sign row = (1^n), last partition
  size_t sgn=idx[N][key(P(N,1))];
  printf("%d\t%zu\t%lld\t%lld\t%lld\t%d\t%s\t%d\t%s\n",N,R,neg[sgn],mn,mz,cn,an.c_str(),cz,az.c_str());
  if(dump){ string fn=string(dump)+"/rows_"+to_string(N)+".tsv"; FILE*F=fopen(fn.c_str(),"w");
    for(size_t i=0;i<R;i++) fprintf(F,"%s\t%lld\t%lld\n",show(parts[N][i]).c_str(),neg[i],zer[i]); fclose(F);}
  return 0;
}
