// g++ -std=c++17 -O3 graph_verify.cpp -o verify && ./verify
// Checks every d-regular simple graph on n=2dr<=12 up to possible repetition.
// A lexicographically maximal upper-triangle string of every isomorphism
// class survives both symmetry reductions below. d=1 is unique.
#include <array>
#include <iostream>
#include <cassert>
using namespace std;
using Table = array<array<int,13>,13>;
struct Graph {
    int adj[12]={};
    void toggle(int i,int j){
        adj[i]^=1<<j;
        adj[j]^=1<<i;
    }
    // red and blue are the sets of remaining vertices on which each
    // colour is still allowed. At most 3^12 leaves, int is safe.
    void count(int red,int blue,int a,int b,Table& t) const {
        int both=red|blue;
        if (!both){ ++t[a][b]; return; }
        int v=__builtin_ctz(both), bit=1<<v;
        count(red&~bit,blue&~bit,a,b,t);
        if(red&bit) count(red&~bit&~adj[v],blue&~bit,a+1,b,t);
        if(blue&bit) count(red&~bit,blue&~bit&~adj[v],a,b+1,t);
    }
    Table evaluate(int n) const {
        Table t{};
        count((1<<n)-1,(1<<n)-1,0,0,t);
        return t;
    }
};
int n,d;
Graph g;
Table target;
int checked;
void visit(int i,int j,int need){
    if(i==n){
        auto t=g.evaluate(n);
        for(int a=0;a<=n;++a) for(int b=0;b<=n;++b) assert(t[a][b]<=target[a][b]);
        ++checked;
        return;
    }
    if(need==0){
        for(int k=i+1;k<n;k++) if(__builtin_popcount(g.adj[k])+n-i-2<d) return;
        // Swapping two vertices with identical prefixes cannot improve
        // the earlier row of a maximal upper-triangle string.
        for(int p=0;p<i;p++){
            int diff=g.adj[p]^g.adj[i];
            if(diff&((1<<p)-1))continue;
            diff &= ~((1<<p)|(1<<i));
            if(diff && ((-diff&diff)&g.adj[i]))return;
        }
        visit(i+1,i+2,i+1==n?0:d-__builtin_popcount(g.adj[i+1]));
        return;
    }
    for(int k=j;k<=n-need;k++){
        if(__builtin_popcount(g.adj[k])==d)continue;
        // Vertices with identical prefixes in rows 0,...,i-1 must have
        // their 1s before their 0s in row i (otherwise swap them).
        if(k>j && ((g.adj[k-1]^g.adj[k])&((1<<i)-1))==0)continue;
        g.toggle(i,k);
        visit(i,k+1,need-1);
        g.toggle(i,k);
    }
}
int main(){
    for(n=2;n<=12;n+=2)for(d=1;d<=n/2;d++)if(n%(2*d)==0){
        Graph reference;
        for(int i=0;i<n;i+=2*d)for(int x=i;x<i+d;x++)for(int y=i+d;y<i+2*d;y++)reference.toggle(x,y);
        target=reference.evaluate(n);
        checked=0;
        visit(0,1,d);
        cout<<"n="<<n<<" d="<<d<<" matrices="<<checked<<" D33="<<target[3][3]<<endl;
    }
}
