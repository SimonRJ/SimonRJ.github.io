#include<bits/stdc++.h>
using namespace std;
using ll=long long;
int n,top,D[21],A[1<<20],adj[21];
ll F[1<<20],G[1<<20],N[21][21]; int cnt[21],minbal[21],minmat[21],isol[21],minbalminima[21];
int mat(int s){
 if(!s)return 0;
 int i=__builtin_ctz(s);s^=1<<i; int best=0;
 for(int m=adj[i]&s;m;m&=m-1){int j=m&-m;best=max(best,1+mat(s^j)); if(best==(__builtin_popcount(s)+1)/2)return best;}
 return max(best,mat(s));
}
void proc(){
 int w=0,as=0;
 F[0]=1; G[top]=1;
 for(int i=0;i<n;i++)fill_n(N[i],n,0);
 for(int s=0;s<top;s++)if(F[s]){
    int a=0;
    for(int u=top^s;u;u&=u-1){int i=__builtin_ctz(u);if((D[i]&s)==D[i]){a|=1<<i;F[s|1<<i]+=F[s];}}
    A[s]=a; w=max(w,__builtin_popcount(a));
 }
 for(int s=top-1;s>=0;s--)if(F[s]){
     ll g=0;
     for(int a=A[s];a;a&=a-1){
         int j=__builtin_ctz(a); ll h=G[s|1<<j];g+=h;
         for(int u=s;u;u&=u-1)N[__builtin_ctz(u)][j]+=h*F[s];
     }
     G[s]=g; F[s]=0;
 }
 int edges=0,active=0;
 fill_n(adj,n,0);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(3*min(N[i][j],N[j][i])>=F[top]){adj[i]|=1<<j;adj[j]|=1<<i;edges++;}
 for(int i=0;i<n;i++)active+=adj[i]>0;
 w=__builtin_popcount(A[0]);int m=mat(top);cnt[w]++;
 if(m<w/2){cerr<<n<<" minima "<<w<<" match "<<m<<" D:";for(int i=0;i<n;i++)cerr<<D[i]<<" ";cerr<<endl;exit(2);}
 if(active<w && w>1 && isol[w]==0){cerr<<"Active "<<active<<" n "<<n<<" w "<<w<<" D:";for(int i=0;i<n;i++)cerr<<D[i]<<" ";cerr<<endl;isol[w]=1;}
 minbal[w]=min(minbal[w],edges);
 minmat[w]=min(minmat[w],m);
 F[top]=0;
}
void gen(int i){
 if(i==n){proc();return;}
 for(int s=0;s<(1<<i);s++){
    bool ideal=true;
    for(int m=s;m;m&=m-1)if(D[__builtin_ctz(m)]&~s){ideal=false;break;}
    if(ideal&&(!i||s>=D[i-1])){D[i]=s;gen(i+1);}
 }
}
int main(int argc,char**argv){
 int limit=argc==2 ? atoi(argv[1]) : 9; if(limit<2 || limit>9)return 2; for(n=2;n<=limit;n++){
    top=(1<<n)-1;
    fill_n(cnt,21,0); fill_n(minbal,21,500); fill_n(minmat,21,30); 
    gen(0);cout<<n<<" #"<<accumulate(cnt,cnt+21,0)<<" min.bal,match by minima: ";for(int w=1;w<=n;w++)cout<<minbal[w]<<","<<minmat[w]<<" ";cout<<endl;
 }
}
