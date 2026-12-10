#define main symmetry_action_cli
#include "classify.cpp"
#undef main
#include "knowledge.hpp"
#include <chrono>
#include <cstdlib>
#include "signed-holes.hpp"
constexpr int words=6;
using Bits=std::array<uint64_t,words>;
struct Tile{std::vector<std::pair<int,int>> pairs;int mask;};
struct Cover{
    Grid base,board; std::vector<std::vector<int>> bycell;std::vector<Tile> tiles;
    std::vector<Bits> compatible;std::vector<Bits> choices;
    uint64_t nodes=0,passed=0,leaves=0,pruned=0; bool timeout=false;
    using Clock=std::chrono::steady_clock;
    Clock::time_point deadline;
    void assign(const Tile& t,bool add){for(auto [p,q]:t.pairs){board[p]=add?q:-2;board[q]=add?p:-2;}}
    FourColumnClosure independent{14};
    PartialSignedClosure signs;bool signed_mode=std::getenv("Z14_SIGNED")!=nullptr;
    bool alternate=std::getenv("Z14_UNION_FIND")!=nullptr;
    bool good(){if(signed_mode)return signs.check(independent,board.data()).accepted();return alternate?independent.check(board.data(),true).accepted():!Knowledge().check(board,10,true);}
    bool live(const Bits& b,int i){return (b[i/64]>>(i%64))&1;}
    void mark(Bits& b,int i){b[i/64]|=1ull<<(i%64);}
    void visit(int mask,const Bits& allowed,int level){
        if(timeout||passed)return;
        if(++nodes%65536==0&&Clock::now()>deadline){timeout=true;return;}
        if(!mask){leaves++;if(!good())return;passed++;std::ofstream f(signed_mode?"involution-signed.txt":"involution-witness.txt",std::ios::app);
            for(int x:board)f<<x<<" ";f<<std::endl;return;}
        int place=-1,least=400;
        for(int m=mask;m;m&=m-1){int c=__builtin_ctz(m),n=0;
            for(int w=0;w<words;w++)n+=__builtin_popcountll(allowed[w]&choices[c][w]);
            if(!n)return;
            if(n<least){least=n;place=c;}
        }
        if(level>=4&&level%2==0&&!good()){pruned++;return;}
        for(int id:bycell[place])if(live(allowed,id)){
            const auto& t=tiles[id];Bits next{};
            for(int w=0;w<words;w++)next[w]=allowed[w]&compatible[id][w];
            assign(t,true);visit(mask^t.mask,next,level+1);assign(t,false);
        }
    }
    void run(std::string label,Types types,const GridPerm& perm,int seconds,uint64_t holes=0){
        auto masks=row_masks(types);std::vector<int> reps;int idx[56]{};
        for(int p=0;p<56;p++){
            base[p]=(masks[p/4]&(1<<(p%4)))?-1:-2;
            if(!(holes>>p&1)&&base[p]==-2&&p<=perm[p]){idx[p]=idx[perm[p]]=reps.size();reps.push_back(p);}
        }
        board=base;int n=reps.size();bycell.resize(n);choices.resize(n);Bits available{};
        for(int i=0;i<n;i++)for(int q=reps[i]+1;q<56;q++)if(base[q]==-2&&!(holes>>q&1)){
            int p=reps[i],s=perm[p],r=perm[q];int j=idx[q];if(j<i)continue;
            if((s==p)!=(r==q))continue;
            Tile t; t.mask=(1<<i)|(1<<j);t.pairs={{p,q}};
            if(p!=s&&q!=s)t.pairs.emplace_back(s,r);
            assign(t,true);bool legal=good();assign(t,false);if(!legal)continue;
            int id=tiles.size();if(id>=64*words)throw std::runtime_error("bit capacity");
            tiles.push_back(t);mark(available,id);
            for(int k=0;k<n;k++)if((t.mask>>k)&1){bycell[k].push_back(id); mark(choices[k],id);}
        }
        compatible.resize(tiles.size());
        for(int a=0;a<int(tiles.size());a++){assign(tiles[a],true);
            for(int b=0;b<a;b++)if(!(tiles[a].mask&tiles[b].mask)){
                assign(tiles[b],true);
                if(good()){mark(compatible[a],b);mark(compatible[b],a);}
                assign(tiles[b],false);
            }
            assign(tiles[a],false);
        }
        deadline=Clock::now()+std::chrono::seconds(seconds);
        visit((1<<n)-1,available,0);
        std::cout<<label<<" options "<<tiles.size()<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<" witnesses "<<passed<<" complete "<<(!timeout&&!passed)<<std::endl;
    }
};
int main(int argc,char** argv){
    if(argc!=4)return 2;
    std::string mode=argv[1];int a=atoi(argv[2]),sec=atoi(argv[3]);
    if(mode=="double"){
        Types t{a,a,4-a,4-a};Cover c;c.run("double-"+std::to_string(a),t,lift(t,{1,0,3,2},offsets(t)),sec);
    }else if(mode=="near"){
        Types t{a,a,4-a,4-a};auto perm=lift(t,{1,0,3,2},offsets(t));auto masks=row_masks(t);
        for(int p=0;p<56;p++)if(p<perm[p]&&!(masks[p/4]&(1<<(p%4)))){
            Cover c;c.run("near-double-"+std::to_string(a)+"-p"+std::to_string(p),t,perm,sec,(1ull<<p)|(1ull<<perm[p]));
            if(c.passed)break;
        }
    }else if(mode=="single"){
        for(int b=0;2*b<=8-2*a;b++){Types t{a,a,b,8-2*a-b};
            for(int u=0;2*u<=t[2];u++)for(int v=0;2*v<=t[3];v++){
                auto o=offsets(t);
                for(int j=0;j<u;j++)std::swap(o[2][2*j],o[2][2*j+1]);
                for(int j=0;j<v;j++)std::swap(o[3][2*j],o[3][2*j+1]);
                auto g=lift(t,{1,0,2,3},o);auto masks=row_masks(t);
                Grid fixed;std::vector<int> free;
                for(int p=0;p<56;p++){fixed[p]=(masks[p/4]&(1<<(p%4)))?-1:-2;
                    if(fixed[p]==-2&&g[p]==p)free.push_back(p);}
                // A fixed cell must match another fixed cell. Enumerate these
                // pairs first and apply complete-edge deletion to this subfamily.
                auto possible=[&](auto&& self)->bool{
                    auto it=std::find_if(free.begin(),free.end(),[&](int p){return fixed[p]==-2;});
                    if(it==free.end()){if(std::getenv("Z14_SIGNED"))return PartialSignedClosure().check(FourColumnClosure(14),fixed.data()).accepted();if(std::getenv("Z14_UNION_FIND"))return FourColumnClosure(14).check(fixed.data(),true).accepted();return !Knowledge().check(fixed,10,true);}
                    int p=*it;
                    for(auto j=it+1;j!=free.end();j++){int q=*j;if(fixed[q]!=-2)continue;
                        fixed[p]=q;fixed[q]=p;bool ok=self(self);fixed[p]=fixed[q]=-2;if(ok)return true;}
                    return false;
                };
                auto label="single-"+std::to_string(a)+"-"+std::to_string(b)+"-"+std::to_string(u)+"-"+std::to_string(v);
                if(!possible(possible)){std::cout<<label<<" impossible fixed block"<<std::endl;continue;}
                Cover c;c.run(label,t,g,sec);
            }
        }
    }else return 2;
}
