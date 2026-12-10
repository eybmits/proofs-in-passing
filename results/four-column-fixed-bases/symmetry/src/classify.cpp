#include "verifier.hpp"
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>

// Input indices: columns 0..3, rows 0..5 are the 2-subsets in lex order;
// singleton rows follow in column order. Lift a column permutation to a grid
// permutation by specifying how to relabel equal-type singleton rows.
using GridPerm=std::array<int,56>;
using ColPerm=std::array<int,4>;
using Grid=std::array<int,56>;
using Action=std::vector<GridPerm>;
using Types=std::array<int,4>;
std::array<int,14> row_masks(Types type){
    std::array<int,14> masks{};int r=0;
    for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)masks[r++]=(1<<a)|(1<<b);
    for(int c=0;c<4;c++)for(int j=0;j<type[c];j++)masks[r++]=1<<c;
    if(r!=14)throw std::runtime_error("row count");return masks;
}
GridPerm lift(Types counts,ColPerm cols,std::array<std::vector<int>,4> offsets){
    auto masks=row_masks(counts);GridPerm g{};
    for(int r=0;r<14;r++){
        int mapped=0;for(int c=0;c<4;c++)if(masks[r]&(1<<c))mapped|=1<<cols[c];
        int s=std::find(masks.begin(),masks.end(),mapped)-masks.begin();
        if(r>=6){int c=__builtin_ctz(masks[r]);int first=std::find(masks.begin(),masks.end(),masks[r])-masks.begin();
          s+=offsets[c][r-first];}
        for(int c=0;c<4;c++)g[4*r+c]=4*s+cols[c];
    }
    auto sorted=g;std::sort(sorted.begin(),sorted.end());for(int i=0;i<56;i++)if(sorted[i]!=i)throw std::runtime_error("invalid action");
    return g;
}
std::array<std::vector<int>,4> offsets(Types counts){
    std::array<std::vector<int>,4> a;
    for(int c=0;c<4;c++)for(int j=0;j<counts[c];j++)a[c].push_back(j);return a;
}
struct Enumerator{
    FourColumnClosure closure{14};
    Grid mate; Action generators; uint64_t count=0,passes=0;int best=10000;
    // Precompute the orbit of each candidate unordered pair as a partial matching.
    std::vector<std::vector<std::vector<std::pair<int,int>>>> choices;
    uint64_t holes=0; bool stop_at_witness=false;
    void enumerate(){
        if(stop_at_witness&&passes)return;
        int p=0;while(p<56&&(mate[p]!=-2||(holes&(1ull<<p))))p++;
        if(p==56){
            count++;auto result=closure.check(mate.data(),holes!=0);
            best=std::min(best,result.rectangles);
            if(result.accepted()){passes++;std::ofstream out("symmetry-witness.txt",std::ios::app);
              for(int x:mate)out<<x<<" ";out<<"\n";}return;
        }
        for(const auto& orbit:choices[p]){
            bool ok=true;for(auto [a,b]:orbit)if(mate[a]!=-2||mate[b]!=-2){ok=false;break;}
            if(!ok)continue;
            for(auto [a,b]:orbit){mate[a]=b;mate[b]=a;}
            enumerate();
            for(auto [a,b]:orbit){mate[a]=-2;mate[b]=-2;}
        }
    }
    void run(std::string name,Types t,Action gens){
        generators=gens;auto masks=row_masks(t);
        choices.clear();choices.resize(56);for(int p=0;p<56;p++)mate[p]=(masks[p/4]&(1<<(p%4)))?-1:-2;
        for(int p=0;p<56;p++)if(mate[p]==-2)for(int q=p+1;q<56;q++)if(mate[q]==-2&&!(holes&(1ull<<q))){
            Grid partial;partial.fill(-1);
            std::vector<std::pair<int,int>> orbit{{p,q}};
            partial[p]=q;partial[q]=p;bool ok=true;
            for(size_t k=0;k<orbit.size()&&ok;k++)for(const auto& g:gens){
                int a=g[orbit[k].first],b=g[orbit[k].second];
                if(partial[a]==b)continue;
                if(partial[a]!=-1||partial[b]!=-1){ok=false;break;}
                partial[a]=b;partial[b]=a;orbit.emplace_back(a,b);
            }
            if(ok&&std::none_of(orbit.begin(),orbit.end(),[&](auto e){return ((1ull<<e.first)|(1ull<<e.second))&holes;}))choices[p].push_back(orbit);
        }
        count=passes=0;best=10000;enumerate();
        std::cout<<name<<" "<<count<<" "<<passes<<" "<<best<<std::endl;
    }
};
int main(int argc,char** argv){
    std::string mode=argc>1?argv[1]:"all";Enumerator e;
    if(mode=="three"||mode=="all")for(int a=0;a<=2;a++)for(int t=0;t<=(8-3*a)/3;t++){
        Types n={a,a,a,8-3*a};auto o=offsets(n);
        for(int j=0;j<t;j++)std::rotate(o[3].begin()+3*j,o[3].begin()+3*j+1,o[3].begin()+3*j+3);
        e.run("C3-a"+std::to_string(a)+"-t"+std::to_string(t),n,{lift(n,{1,2,0,3},o)});
    }
    Types n={2,2,2,2};
    if(mode=="cyclic"||mode=="all")for(int twist=0;twist<=1;twist++){auto o=offsets(n);
        if(twist)std::swap(o[0][0],o[0][1]);
        e.run("C4-twist"+std::to_string(twist),n,{lift(n,{1,2,3,0},o)});
    }
    if(mode=="klein"||mode=="all"){
        // Conjugating by independent sheet swaps normalizes the first
        // generator's shifts on columns 0 and 2. Keep all second lifts.
        for(int k=0;k<4;k++)for(int h=0;h<16;h++){
            auto u=offsets(n),v=offsets(n);
            for(int i=0;i<2;i++)if(k&(1<<i))std::swap(u[2*i+1][0],u[2*i+1][1]);
            for(int c=0;c<4;c++)if(h&(1<<c))std::swap(v[c][0],v[c][1]);
            e.run("V4-k"+std::to_string(k)+"-h"+std::to_string(h),n,
                {lift(n,{1,0,3,2},u),lift(n,{2,3,0,1},v)});
        }
    }
    return 0;
}
