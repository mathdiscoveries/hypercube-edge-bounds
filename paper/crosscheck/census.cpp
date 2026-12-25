#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Mask = uint32_t;
array<int,8> even_label,odd_label,row,odd_allowed;
array<array<int,16>,8> odd_masks;
array<array<int,8>,8> edge_ids;
vector<array<int,32>> group;
map<Mask,int> orbit_counts;
int target;
long long leaves, valid_total;
int bitcount(int n){return __builtin_popcount(n);}
void check() {
    ++leaves;
    // Every opposite-color pair must have odd distance at most 3.
    // Conversely every same-color pair has a path of length at most 4
    // through a neighbor of its destination, and no vertex is isolated.
    for(int i=0;i<8;++i) {
        int reachable=row[i];
        for(int j=0;j<8 && reachable!=255;++j)
            if(row[i]&row[j]) reachable |= row[j];
        if(reachable!=255) return;
    }
    ++valid_total;
    Mask mask=0;
    for(int i=0;i<8;++i)
        for(int j=0;j<8;++j)
            if(row[i]&(1<<j)) mask |= Mask{1}<<edge_ids[i][j];
    Mask smallest=mask;
    for(auto &image:group) {
        Mask rest=mask, mapped=0;
        while(rest){
            int bit=__builtin_ctz(rest);
            rest &= rest-1;
            mapped |= Mask{1}<<image[bit];
        }
        smallest=min(smallest,mapped);
    }
    ++orbit_counts[smallest];
}
void choose(int i,int cost) {
    if(i==8) { if(cost==target) check(); return; }
    for(int subset=3;subset<16;++subset) {
        const int num=bitcount(subset);
        if(num<2 || cost+num+2*(7-i)>target || cost+num+4*(7-i)<target) continue;
        row[i]=odd_masks[i][subset]; choose(i+1,cost+num);
    }
}
int main(){
    int nEven=0,nOdd=0;array<int,16> eindex{},oindex{};
    for(int label=0;label<16;++label)
        if(bitcount(label)%2) {oindex[label]=nOdd;odd_label[nOdd++]=label;}
        else {eindex[label]=nEven;even_label[nEven++]=label;}
    array<pair<int,int>,32> edges; int count=0;
    for(int i=0;i<8;i++) {
        const int label=even_label[i];
        for(int axis=0;axis<4;axis++) {
            const int other=label^(1<<axis), o=oindex[other];
            edge_ids[i][o]=count;edges[count++]={label,other};
            for(int subset=0;subset<16;++subset)
                if(subset & (1<<axis)) odd_masks[i][subset] |= (1<<o);
        }
    }
    array<int,4> perm{0,1,2,3};
    do { for(int translation=0; translation<16; ++translation) {
        array<int,16> vertex_image{};
        for(int u=0;u<16;++u) {
            int v=translation;
            for(int axis=0;axis<4;++axis)if(u&(1<<axis))v^=1<<perm[axis];
            vertex_image[u]=v;
        }
        array<int,32> image{};
        for(int k=0;k<32;++k) {
            int u=vertex_image[edges[k].first], v=vertex_image[edges[k].second];
            if(bitcount(u)%2) swap(u,v);
            image[k]=edge_ids[eindex[u]][oindex[v]];
        }
        group.push_back(image);
    } } while(next_permutation(perm.begin(),perm.end()));
    for(target=19;target<=20;++target) {
        leaves=0;valid_total=0;orbit_counts.clear();choose(0,0);
        map<int,int> stabilizers;
        for(auto [key,num]:orbit_counts) { if(384%num) return 2; ++stabilizers[384/num]; }
        printf("edges %d candidate graphs (even degree >=2) %lld valid %lld orbits %zu group %zu\n",
               target,leaves,valid_total,orbit_counts.size(),group.size());
        for(auto [order,num]:stabilizers)printf("stabilizer order %d: %d orbits\n",order,num);
    }
}
