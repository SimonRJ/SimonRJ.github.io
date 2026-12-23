// g++ -std=c++17 -O3 algtree.cpp -o algtree && ./algtree 22
// Test k=floor(n/3) for one representative of each unlabelled tree.
// A fingerprint is a sum over cuts of products of weights of component sizes.
// Equal multisets necessarily give equal fingerprints, even after reduction
// modulo 2^64. Distinct fingerprints thus certify inequality. If a collision
// is reported one still needs to compare the underlying multisets.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Word = uint64_t;
constexpr int N = 23;
Word weight[N];

struct RootedForest {
    // x[i][a] leaves the root component of size i unweighted, with a cuts.
    // The one-vertex tree has root size 1 and no cuts.
    Word x[N][N]{};
    int n = 1;
    RootedForest() { x[1][0] = 1; }
    void attach(const RootedForest &branch) {
        RootedForest out;
        out.x[1][0] = 0;
        out.n = n + branch.n;
        for (int i=1; i<=n; ++i)
            for (int a=0; a<=n-i; ++a) if (Word f=x[i][a])
                for (int j=1; j<=branch.n; ++j)
                    for (int b=0; b<=branch.n-j; ++b) if (Word g=branch.x[j][b]) {
                        out.x[i+j][a+b] += f*g; // join
                        out.x[i][a+b+1] += f*g*weight[j]; // cut
                    }
        *this = out;
    }
};

struct Node { string code; RootedForest f; };
vector<Node> roots[N];
using Children = vector<pair<int,int>>;
string code(const Children &v, int start = 0) {
    string r = "(";
    for (int i=start; i<int(v.size()); ++i)
        r += roots[v[i].first][v[i].second].code;
    return r + ")";
}
vector<Word> found;
int n;

void enumerate(Children &v, const RootedForest &p, int maxSize, int first, bool unrooted) {
    if (p.n == n) {
        if (!unrooted) {
            roots[n].push_back({code(v),p});
            return;
        }
        // Enumerate at a centroid. In the bicentroid case, tie-break by
        // ordering the two rooted halves split at their common edge.
        auto [size,idx] = v[0];
        if (size*2 == n && roots[size][idx].code > code(v,1)) return;
        Word sum = 0;
        for (int i=1; i<=n; ++i) sum += weight[i]*p.x[i][n/3];
        found.push_back(sum);
        return;
    }
    // Nonincreasing branch sizes and nondecreasing indices at equal size
    // enumerate every multiset of branches exactly once.
    for (int s=min(maxSize,n-p.n); s>=1; --s)
        for (int j=(s==maxSize ? first : 0); j<int(roots[s].size()); ++j) {
            RootedForest next = p;
            next.attach(roots[s][j].f);
            v.push_back({s,j});
            enumerate(v,next,s,j,unrooted);
            v.pop_back();
        }
}

int main(int argc, char** argv) {
    int limit = argc > 1 ? stoi(argv[1]) : 16;
    if (limit < 4 || limit >= N) return 2;
    mt19937_64 gen(0x717255);
    for (auto &w: weight) w=gen();
    Children branches;
    for (n=1; n<=limit/2; ++n) enumerate(branches,RootedForest(),n-1,0,false);
    for (n=4; n<=limit; ++n) {
        found.clear();
        enumerate(branches,RootedForest(),n/2,0,true);
        sort(found.begin(),found.end());
        auto dups = found.end()-unique(found.begin(),found.end());
        cout << n << " vertices, " << found.size() << " trees, " << dups << " duplicated fingerprints" << endl;
        if (dups) return 1;
    }
}
