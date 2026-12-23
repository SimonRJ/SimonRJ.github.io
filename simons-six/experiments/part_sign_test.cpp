// Exact rectangular sign counts for S_n, n = 10, 20, 30.
// g++ -O3 -std=c++17 -march=native part_sign_test.cpp -o part_test && ./part_test
// Uses less than 1 GB of RAM. GCC or Clang and 64-bit arithmetic expected.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Count = int64_t;
constexpr int N = 30;
vector<Mask> parts[N+1];
unordered_map<Mask,int> index_of[N+1];
vector<Count> table[N+1];

// The beta-set encoding has a 1 in position lambda_i+N-i for each 1<=i<=N.
void gen(int n, int left, int limit, int slots, Mask mask) {
    if (!left) {
        mask |= (1ULL << slots)-1;
        index_of[n][mask]=parts[n].size();
        parts[n].push_back(mask);
        return;
    }
    for (int j=min(limit,left); j>=1; --j)
        gen(n,left-j,j,slots-1,mask | (1ULL << (slots+j-1)));
}

void build(int n) {
    const int p=parts[n].size();
    vector<vector<pair<int,int>>> cols(n+1);
    // Group columns by largest part k and store the index after deleting it.
    for (int j=0;j<p;++j) {
        Mask m=parts[n][j];
        int top=63-__builtin_clzll(m), k=top-N+1;
        Mask tail=((m^(1ULL<<top))<<1)|1;
        cols[k].push_back({j,index_of[n-k].at(tail)});
    }
    table[n].resize(p*p);
    for (int i=0;i<p;++i) {
        Mask m=parts[n][i];
        for (int k=1;k<=n;++k) {
            // Murnaghan-Nakayama: move a bead down k into an empty slot.
            for (Mask a=m&~(m<<k);a;a&=a-1) {
                int t=__builtin_ctzll(a);
                if(t<k) continue;
                Mask start=1ULL<<t, dest=start>>k;
                int sign=__builtin_popcountll(m & (start-dest))%2 ? -1 : 1;
                int row=index_of[n-k].at(m^start^dest);
                const Count* old=&table[n-k][row*parts[n-k].size()];
                for(auto [col,short_col]:cols[k])
                    table[n][i*p+col]+=sign*old[short_col];
            }
        }
    }
}

void measure(int n) {
    const int p=parts[n].size(), w=(p+63)/64;
    vector<Mask> pos(p*w),neg(p*w);
    Count nonzero=0;
    for(int j=0;j<p;++j) {
        __int128 norm=0, centralizer=1;
        for(int i=0;i<p;++i) {
            Count x=table[n][i*p+j];
            norm+=__int128(x)*x;
            if(!x) continue;
            ++nonzero;
            (x>0?pos:neg)[i*w+j/64]|=1ULL<<(j%64);
        }
        int freq[N+1]={};
        Mask m=parts[n][j];
        for(int l=1;l<=N;++l) {
            int q=__builtin_ctzll(m)-l+1;
            m&=m-1;
            if(q) centralizer*=q*++freq[q];
        }
        assert(centralizer==norm);
    }
    Count patterns[16]={};
    const int flip[4]={0,2,1,3};
    for(int i=0;i<p;++i) for(int j=0;j<i;++j) {
        // Count joint column types (++,+-,-+,--) for rows i,j.
        int c[4]={};
        for(int k=0;k<w;++k) {
            Mask x=pos[i*w+k], y=neg[i*w+k], z=pos[j*w+k], t=neg[j*w+k];
            c[0]+=__builtin_popcountll(x&z);
            c[1]+=__builtin_popcountll(x&t);
            c[2]+=__builtin_popcountll(y&z);
            c[3]+=__builtin_popcountll(y&t);
        }
        // Exclude repeated columns. Include both orders of the rows.
        for(int u=0;u<4;++u) for(int v=0;v<4;++v) {
            Count cnt=Count(c[u])*(c[v]-(u==v));
            patterns[4*u+v]+=cnt;
            patterns[4*flip[u]+flip[v]]+=cnt;
        }
    }
    Count total=accumulate(patterns,patterns+16,Count(0));
    double tv=0;
    for(auto count:patterns) tv+=abs(count/double(total)-1.0/16)*0.5;
    cout<<setprecision(10)<<"n="<<n<<" p="<<p<<" nonzero_fraction="<<nonzero/double(p*p)
        <<" total="<<total<<" min="<<*min_element(patterns,patterns+16)/double(total)
        <<" max="<<*max_element(patterns,patterns+16)/double(total)<<" TV="<<tv<<"\n";
    for(auto count:patterns) cout<<count<<" ";
    cout<<endl;
}
int main() {
    table[0]={1};
    gen(0,0,0,N,0);
    for(int n=1;n<=N;++n) {
        gen(n,n,n,N,0);
        build(n);
        if(n%10==0) measure(n);
    }
}
