// Exhaustive decision search for 26 disjoint hats on the side-6 torus.
// The 25-hat witness is in hats.json. Only standard C++17 is required.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int n=6, K=6*n*n, M=12*n*n, target=26;
using Tile = array<int,8>;
vector<Tile> tiles;
vector<int> on[K];       // placements using a kite
int choices[K], blocked[M]; // available placements, number of blocked kites
bool used[K];
uint64_t calls;

void occupy(int x) {
    assert(!used[x]);
    used[x]=true;
    for(int t:on[x]) if(blocked[t]++==0)
        for(int k:tiles[t]) --choices[k];
}

void free_kite(int x) {
    used[x]=false;
    for(int t:on[x]) if(--blocked[t]==0)
        for(int k:tiles[t]) ++choices[k];
}

bool search(int count,int gap_budget) {
    ++calls;
    if(count==target) return true;
    int x=-1;
    for(int i=0;i<K;++i) if(!used[i] && (x<0 || choices[i]<choices[x])){
        x=i;
        if(!choices[x]) break;
    }
    assert(x>=0);
    // The chosen kite is either covered by one of these tiles, or vacant.
    for(int t:on[x]) if(!blocked[t]){
        for(int k:tiles[t]) occupy(k);
        if(search(count+1,gap_budget)) return true;
        for(int k:tiles[t]) free_kite(k);
    }
    if(gap_budget>0){
        occupy(x);
        if(search(count,gap_budget-1)) return true;
        free_kite(x);
    }
    return false;
}

int main() {
    int hat[8][3]={{0,0,0},{0,0,1},{0,0,4},{0,0,5},
                   {1,-1,1},{1,-1,2},{1,0,3},{1,0,4}};
    for(int b=0;b<2;++b){
        for(int r=0;r<6;++r){
            for(int i=0;i<n;++i) for(int j=0;j<n;++j){
                Tile t;
                int s=0;
                for(auto [x,y,k]:hat){
                    int z=6*(((i+x+n)%n)*n+(j+y+n)%n)+k;
                    t[s++]=z;
                    on[z].push_back(tiles.size());
                    ++choices[z];
                }
                tiles.push_back(t);
            }
            for(auto &[x,y,k]:hat){ int a=-y; y+=x; x=a; k=(k+1)%6; }
        }
        for(auto &[x,y,k]:hat){ y=-x-y; k=(6-k)%6; }
    }
    assert(tiles.size()==M);
    for(int v:choices) assert(v==16);
    // A nonempty packing has a tile that can be moved to placement 0
    // by a symmetry of the torus. Use that tile to break symmetry.
    for(int k:tiles[0]) occupy(k);
    bool possible=search(1,K-8*target);
    cout<<"n = "<<n<<", target "<<target<<" hats, possible = "
        <<boolalpha<<possible<<", search nodes = "<<calls<<endl;
    return possible?1:0;
}
