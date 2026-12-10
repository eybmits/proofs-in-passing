#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

// Standalone exact matching search for the full, two-cells-per-edge board.
using word = uint64_t;
constexpr int R=14, C=4, N=R*C, F=36, V=547, E=F*(F-1)/2;

constexpr word ALL=(word{1}<<F)-1;
inline word bit(int i){return word{1}<<i;}
inline int lowest(word w){return __builtin_ctzll(w);}
inline int count(word w){return __builtin_popcountll(w);}
int a[C], base_row[R], cell[F], cid[N][N], edgeid[F][F], ep[E][2], pairtype[E], coltype[C][C], rows_per_type[C], edge_rowbits[E];
int c2[C][C], cmask[10], card[10], base_index[N], free_index[N];
std::vector<std::pair<int,int>> starts;
word base, freemask[C], free_row[R], cbits[E];
int picked[18], mate[N], rowuse[R];
std::array<uint64_t,19> depth{},cuts{}, dead{};
uint64_t tests=0, leaves=0;
auto started=std::chrono::steady_clock::now();
double limit_seconds=3000;
bool bounded=false, found=false, inventory=false, triples=false;
int start_root=0, stop_root=999, restrict_profile=-1, skip_profile=-1, layer=-1, prefix=-1, forced_p=-1, forced_q=-1; bool use_tips=false, extra_hall=false, residual=false, swapped=false;
int split_depth=-1, split_first=0, split_last=0;
std::vector<std::array<int,10>> profiles;

struct Activity {
    std::array<word,F> domain{};
    std::vector<int> profiles;
};

struct UF {
    short p[V];
    UF(){std::iota(p,p+V,short(0));}
    int root(int i){while(i!=p[i]){p[i]=p[p[i]];i=p[i];}return i;}
    void unite(int i,int j){i=root(i); j=root(j); if(i!=j){if(i>j)std::swap(i,j);p[j]=i;}}
};
// Every rectangle is a single boolean fact: the fact that its two diagonals
// have reached their respective prescribed values. A resolved edge permits
// transport of that fact across either endpoint. Unknowns propagate only from
// grounded facts.
bool closure(word occupied, int k){
    ++tests;
    uint8_t rows[R];
    for(int r=0;r<R;r++)rows[r]=(occupied>>(4*r))&15;
    UF u;
    short unknown[V]; int nu=0;
    for(int t=0;t<6;t++){
        int rm=0;
        for(int r=0;r<R;r++)if((rows[r]&cmask[t])==cmask[t])rm|=1<<r;
        int offset=1+t*(R*(R-1)/2);
        // Rectangles not fully occupied directly transfer from a hole.
        for(int j=1;j<R;j++){
            const int start=offset+j*(j-1)/2;
            if(!(rm&(1<<j))){std::fill(u.p+start,u.p+start+j,0);continue;}
            for(int i=0;i<j;i++)if(rm&(1<<i))unknown[nu++]=start+i;
                                 else u.p[start+i]=0;
        }
    }
    if(!nu)return true;
    unsigned unresolved=(1u<<k)-1;
    // Complementary selected edges are grounded immediately.
    for(int s=0;s<k;s++){
        const auto &e=ep[picked[s]];int p=cell[e[0]],q=cell[e[1]];
        int id=cid[p][q];
        if(!id)continue;
        int x=(p&~3)+(q&3),y=(q&~3)+(p&3);
        if(mate[x]==y)u.p[id]=0;
    }
    int cells[N], nc=0;
    for(word w=occupied;w;w&=w-1)cells[nc++]=lowest(w);
    while(unresolved){
        unsigned active=0;
        for(unsigned w=unresolved;w;w&=w-1){
            int s=__builtin_ctz(w);
            const auto &e=ep[picked[s]];int p=cell[e[0]],q=cell[e[1]];
            if(u.root(cid[p][q])==0)active|=1u<<s;
        }
        if(!active)return false;
        unresolved^=active;
        while(active){
            int s=__builtin_ctz(active);active&=active-1;
            const auto &e=ep[picked[s]];int p=cell[e[0]],q=cell[e[1]];
            for(int t=0;t<nc;t++){
                int x=cells[t],v=cid[p][x],w=cid[q][x];
                if(u.p[v]!=u.p[w])u.unite(v,w);
            }
        }
    }
    for(int j=0;j<nu;j++)if(u.root(unknown[j])!=0)return false;
    return true;
}

void make_profiles(int cur, std::array<int,4> remaining, std::array<int,10> x){
    int i=0,j=0;
    for(i=0;i<4;i++){for(j=i;j<4;j++)if(coltype[i][j]==cur)break;if(j<4)break;}
    if(cur==10){
        if(std::any_of(remaining.begin(),remaining.end(),[](int r){return r!=0;}))return;
        for(i=0;i<4;i++)for(j=i+1;j<4;j++)
            if(x[coltype[i][i]]+x[coltype[j][j]]+x[coltype[i][j]]>9-a[i]-a[j])return;
        profiles.push_back(x);return;
    }
    int max=i==j?remaining[i]/2:std::min(remaining[i],remaining[j]);
    for(int n=0;n<=max;n++){
        auto rest=remaining;rest[i]-=n;rest[j]-=n;x[cur]=n;
        make_profiles(cur+1,rest,x);
    }
}

void initialize(){
    int r=0,t=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        cmask[t]=(1<<i)|(1<<j);c2[i][j]=c2[j][i]=t++;
        base_row[r++]=(1<<i)|(1<<j);
    }
    for(int i=0;i<4;i++)for(int z=0;z<a[i];z++)base_row[r++]=1<<i;
    assert(r==R);
    int nf=0;
    for(int i=0;i<R;i++)for(int j=0;j<4;j++)if(base_row[i]&(1<<j))base|=bit(4*i+j);
        else{cell[nf]=4*i+j;free_row[i]|=bit(nf);freemask[j]|=bit(nf++);}
    int one=0;
    for(int p=0;p<N;p++)if(base&bit(p))base_index[p]=one++;
    for(int i=0;i<F;i++)free_index[cell[i]]=i;
    for(int t=0;t<6;t++)card[t]=2;
    for(int c=0;c<4;c++){cmask[6+c]=15^(1<<c);card[6+c]=3;}
    for(int p=0;p<N;p++)if(base&bit(p))for(int q=p+1;q<N;q++)if((base&bit(q))&&p/4!=q/4&&p%4!=q%4){
        int x=(p&~3)+(q&3),y=(q&~3)+(p&3);bool xb=base&bit(x),yb=base&bit(y);
        if(xb!=yb)starts.push_back(xb?std::pair{x,y}:std::pair{y,x});
    }
    int cod=0;
    for(int i=0;i<4;i++)for(int j=i;j<4;j++)coltype[i][j]=coltype[j][i]=cod++;
    for(int p=0;p<N;p++)for(int q=0;q<N;q++){
        int i=p/4,j=q/4, c=p%4,d=q%4;
        if(i>j)std::swap(i,j);
        cid[p][q]=(i==j||c==d)?0:1+c2[c][d]*91+j*(j-1)/2+i;
    }
    int n=0;
    for(int i=0;i<F;i++)for(int j=i+1;j<F;j++){
        edgeid[i][j]=edgeid[j][i]=n;
        ep[n][0]=i;ep[n][1]=j;
        pairtype[n]=coltype[cell[i]%4][cell[j]%4];
        edge_rowbits[n]=(1<<int(cell[i]/4))|(1<<int(cell[j]/4));
        cbits[n]=bit(cell[i])|bit(cell[j]);
        ++n;
    }
    std::array<int,4> sizes;
    for(int i=0;i<4;i++)sizes[i]=11-a[i];
    make_profiles(0,sizes,{});
    std::fill(mate,mate+N,-1);
}

// For each column pair, every two-edge confined to it must choose a distinct
// supporting row that has no one-edge in that pair of columns. This is Hall's
// criterion applied to the two-column SOS upper bound. Each edge has one or two
// eligible endpoints, so feasibility means that each graph component has at
// most as many edges as vertices.
struct Hall {
    uint8_t parent[10][R]{}, cyclic[10][R]{};
    Hall(){for(auto &p:parent)std::iota(p,p+R,uint8_t(0));}
    int root(int t,int i){while(i!=parent[t][i])i=parent[t][i];return i;}
    bool add(int e){
        int p=cell[ep[e][0]],q=cell[ep[e][1]], c=p%4,d=q%4,i=p/4,j=q/4;
        const int bits=(1<<c)|(1<<d);
        for(int t=0;t<(extra_hall?10:6);t++)if((cmask[t]&bits)==bits){
            const auto im=base_row[i]&cmask[t],jm=base_row[j]&cmask[t];
            if(t>=6&&(!im||!jm))continue;
            int u=count(im)==card[t]-2?root(t,i):-1;
            int v=count(jm)==card[t]-2?root(t,j):-1;
            if(u<0&&v<0)return false;
            if(u<0)u=v;
            if(v<0)v=u;
            if(u==v){if(cyclic[t][u])return false;cyclic[t][u]=1;}
            else{
                if(cyclic[t][u]&&cyclic[t][v])return false;
                parent[t][v]=u;cyclic[t][u]|=cyclic[t][v];
            }
        }
        return true;
    }
};

typedef std::array<word,F> Domains;
std::array<Domains,E> compatible;
void mix(int e,bool on){
    int p=cell[ep[e][0]],q=cell[ep[e][1]];
    mate[p]=on?q:-1;mate[q]=on?p:-1;
}

Domains precompute(){
    Domains initial{};
    std::vector<int> good;
    for(int e=0;e<E;e++){
        picked[0]=e;mix(e,true);Hall h;
        if(h.add(e)&&closure(base|cbits[e],1)){
            const auto &p=ep[e];
            initial[p[0]]|=bit(p[1]);initial[p[1]]|=bit(p[0]);good.push_back(e);
        }
        mix(e,false);
    }
    for(size_t u=0;u<good.size();u++){
        int e=good[u];picked[0]=e;mix(e,true);
        Hall h;if(!h.add(e))std::abort();
        for(size_t v=u+1;v<good.size();v++){
            int f=good[v];if(cbits[e]&cbits[f])continue;
            picked[1]=f;mix(f,true);auto hf=h;
            if(hf.add(f)&&closure(base|cbits[e]|cbits[f],2)){
                const auto &p=ep[e],&q=ep[f];
                compatible[e][q[0]]|=bit(q[1]);compatible[e][q[1]]|=bit(q[0]);
                compatible[f][p[0]]|=bit(p[1]);compatible[f][p[1]]|=bit(p[0]);
            }
            mix(f,false);
        }
        mix(e,false);
    }
    return initial;
}

// Only materialize triples that fail on three disjoint individually and
// pairwise compatible edges. A negative triple excludes it at every depth.
std::vector<uint16_t> forbidden_third[E*(E-1)/2];
int two_id(int e, int f){if(e>f)std::swap(e,f);return f*(f-1)/2+e;}
void precompute_triples(const Domains &initial){
    uint64_t checked=0,bad=0;
    for(int e=0;e<E;e++){
        const auto &p=ep[e];
        if(!(initial[p[0]]&bit(p[1])))continue;
        picked[0]=e;mix(e,true);Hall he;he.add(e);
        for(int f=e+1;f<E;f++){
            const auto &q=ep[f];
            if(!(compatible[e][q[0]]&bit(q[1])))continue;
            picked[1]=f;mix(f,true);auto hf=he;hf.add(f);
            for(int i=q[0];i<F;i++){
                word w=compatible[e][i]&compatible[f][i];
                if(i==q[0])w&=~(bit(q[1]+1)-1);
                else w&=~(bit(i+1)-1);
                for(;w;w&=w-1){
                    int j=lowest(w),g=edgeid[i][j];checked++;
                    auto hg=hf;picked[2]=g;mix(g,true);
                    if(!hg.add(g)||!closure(base|cbits[e]|cbits[f]|cbits[g],3)){
                        bad++;
                        forbidden_third[two_id(e,f)].push_back(g);
                        forbidden_third[two_id(e,g)].push_back(f);
                        forbidden_third[two_id(f,g)].push_back(e);
                    }
                    mix(g,false);
                }
            }
            mix(f,false);
        }
        mix(e,false);
    }
    std::cerr<<"triple_checked="<<checked<<" triple_forbidden="<<bad<<"\n";
}
// Trace unbranched components of the optimistic, fully occupied terminal
// transfer graph. The only possible next transfer at a one-edge / two-edge
// pair exchanges the two-edge representative. If two open stubs opposite
// the same singleton are joined, two ungrouded leaves become a closed path.
bool tip_domains(word remaining, Domains &dom){
    int endpoints[F]={};
    for(auto [s,p]:starts){
        for(int steps=0;;steps++){
            if(mate[p]<0){
                endpoints[free_index[p]]|=1<<base_index[s];break;
            }
            int q=mate[p];
            if(q/4==s/4||q%4==s%4)break;
            int x=(s&~3)+(q&3),y=(q&~3)+(s&3);
            bool bx=base&bit(x),by=base&bit(y);
            if(!bx&&!by)break;
            if(bx&&by)return false;
            s=bx?x:y;p=bx?y:x;
            if(steps>V)std::abort();
        }
    }
    for(word w=remaining;w;w&=w-1){
        int i=lowest(w);
        if(!endpoints[i])continue;
        for(word d=dom[i]&remaining&~(bit(i+1)-1);d;d&=d-1){
            int j=lowest(d);
            if(endpoints[i]&endpoints[j]){dom[i]&=~bit(j);dom[j]&=~bit(i);}
        }
    }
    return true;
}
int counts[10];

// A swap of zero-singleton columns 0 and 1 preserves these profiles. Once the
// four cells in column 3 have all been paired, their boundary cannot change.
// Normalize the seven indistinguishable column-3 singleton rows by order of
// first occurrence in this boundary before comparing it with its mirror.
bool canonical_outer_column(){
    static constexpr int cols[4]={1,0,2,3};
    static constexpr int rows[14]={0,3,4,1,2,5,6,7,8,9,10,11,12,13};
    static constexpr int outer[4]={3,7,15,27};
    std::array<int,4> codes[2];
    for(int reflect=0;reflect<2;reflect++){
        int next=7,labels[14]={};
        for(int i=0;i<4;i++){
            int p=outer[i];if(reflect)p=4*rows[p/4]+3;
            int q=mate[p];if(q<0)return true;
            int r=q/4,c=q%4;
            if(reflect){r=rows[r];c=cols[c];}
            if(r>=7){if(!labels[r])labels[r]=next++;r=labels[r];}
            codes[reflect][i]=4*r+c;
        }
    }
    return codes[0]<=codes[1];
}

bool quota_matching(word remaining, const Domains &dom, std::array<int,10> &needed){
    if(!remaining)return true;
    word allowed[4]={};
    for(int c=0;c<4;c++)for(int d=0;d<4;d++)if(needed[coltype[c][d]])allowed[c]|=freemask[d];
    int p=-1,score=100,available[4][4]={};
    word choices=0;
    for(word w=remaining;w;w&=w-1){
        int i=lowest(w),c=cell[i]%4;
        word choices_i=dom[i]&remaining&allowed[c];
        int n=count(choices_i);
        if(n==0)return false;
        if(n<score){p=i;score=n;choices=choices_i;}
        for(int d=0;d<4;d++)if(choices_i&freemask[d])available[c][d]++;
    }
    for(int c=0;c<4;c++)for(int d=c;d<4;d++){
        int n=needed[coltype[c][d]];
        if(c==d){if(2*n>available[c][d])return false;}
        else if(n>std::min(available[c][d],available[d][c]))return false;
    }
    for(word w=choices;w;w&=w-1){
        int q=lowest(w),t=pairtype[edgeid[p][q]];
        needed[t]--;
        bool ok=quota_matching(remaining&~(bit(p)|bit(q)),dom,needed);
        needed[t]++;
        if(ok)return true;
    }
    return false;
}

uint64_t printed=0;
void status(){
    std::cerr<<"elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()<<" nodes="<<std::accumulate(depth.begin(),depth.end(),uint64_t{0})<<" leaves="<<leaves<<" full-tests="<<tests<<" depths=";
    for(auto n:depth)std::cerr<<n<<",";
    std::cerr<<"\n";
}

void solve(int k,word remaining,word occupied,const Domains &dom,const Hall &h,const std::vector<int>&prof){
    depth[k]++;
    if(k==split_depth){
        const uint64_t index=depth[k]-1;
        if(index<static_cast<uint64_t>(split_first)||index>static_cast<uint64_t>(split_last))return;
        std::cerr<<"entered_prefix="<<index<<"\n";
    }
    if(k==18){
        leaves++;found=true;
        std::cout<<"WITNESS ";
        for(int s=0;s<18;s++){auto &e=ep[picked[s]];std::cout<<cell[e[0]]<<"-"<<cell[e[1]]<<" ";}
        std::cout<<"\n"<<std::flush;return;
    }
    if((layer>=0&&!(remaining&freemask[layer]))||k==prefix){
        std::cout<<"layer ";
        for(int i=0;i<k;i++)std::cout<<cell[ep[picked[i]][0]]<<"-"<<cell[ep[picked[i]][1]]<<" ";
        std::cout<<"\n";leaves++;return;
    }
    ++printed;
    if((printed & ((1<<17)-1))==0){
        double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
        static double next=20;
        if(elapsed>=next){status();next=elapsed+20;}
        if(elapsed>=limit_seconds){bounded=true;return;}
    }
    Domains tipped;
    if(use_tips){
        tipped=dom;
        if(!tip_domains(remaining,tipped))return;
    }
    const Domains &live=use_tips?tipped:dom;
    std::vector<int> reduced;
    bool screen=residual&&k>=8&&k<=16;
    if(screen){
        for(int x:prof){
            auto need=profiles[x];for(int c=0;c<10;c++)need[c]-=counts[c];
            if(quota_matching(remaining,live,need))reduced.push_back(x);
        }
        if(reduced.empty())return;
    }
    const auto &possible=screen?reduced:prof;
    int p=-1,score=100, type_remaining=0;
    for(int t=0;t<10;t++)for(int x:possible)if(profiles[x][t]>counts[t]){type_remaining|=1<<t;break;}
    word allowed[4]={};
    for(int c=0;c<4;c++)for(int d=0;d<4;d++)
        if(type_remaining&(1<<coltype[c][d]))allowed[c]|=freemask[d];
    for(word w=remaining&(layer<0?ALL:freemask[layer]);w;w&=w-1){
        int i=lowest(w);int n=count(live[i]&remaining&allowed[cell[i]%4]);
        if(!n){dead[k]++;return;}
        if(n<score){score=n;p=i;}
    }
    if(k==0&&forced_p>=0)p=free_index[forced_p];
    const int pr=cell[p]/4;rowuse[pr]++;
    int root_index=0;
    word choices=live[p]&remaining&allowed[cell[p]%4];
    if(k==0&&forced_q>=0)choices&=bit(free_index[forced_q]);
    // Choose a representative partner among untouched identical singleton rows.
    int seen[4]={};
    for(word w=choices;w&&!bounded&&!found;w&=w-1){
        int q=lowest(w),qr=cell[q]/4,qc=cell[q]%4;
        if(qr>=6&&!rowuse[qr]){
            int b=__builtin_ctz(base_row[qr]);int flag=1<<qc;
            if(seen[b]&flag)continue;
            seen[b]|=flag;
        }
        if(k==0){
            int index=root_index++;
            if(inventory){std::cout<<"root="<<index<<" cells="<<cell[p]<<","<<cell[q]<<"\n";continue;}
            if(index<start_root||index>stop_root)continue;
            std::cerr<<"entered_root="<<index<<" cells="<<cell[p]<<","<<cell[q]<<"\n";
        }
        int e=edgeid[p][q],t=pairtype[e];Hall next=h;
        if(!next.add(e)){cuts[k]++;continue;}
        picked[k]=e;mix(e,true);
        const word occ=occupied|cbits[e];
        if((!swapped||((cell[p]%4!=3&&cell[q]%4!=3)||canonical_outer_column()))&&(k<2||closure(occ,k+1))){
            std::vector<int> np;np.reserve(possible.size());
            for(int x:possible)if(profiles[x][t]>counts[t])np.push_back(x);
            Domains nd;const auto &comp=compatible[e];
            for(int i=0;i<F;i++)nd[i]=live[i]&comp[i];
            if(triples)for(int j=0;j<k;j++)
                for(int g:forbidden_third[two_id(picked[j],e)]){
                    const auto &v=ep[g];nd[v[0]]&=~bit(v[1]);nd[v[1]]&=~bit(v[0]);
                }
            rowuse[qr]++;counts[t]++;
            solve(k+1,remaining&~(bit(p)|bit(q)),occ,nd,next,np);
            counts[t]--;rowuse[qr]--;
        }
        mix(e,false);
    }
    rowuse[pr]--;
}

int main(int argc,char **argv){
    if(argc<2||std::string(argv[1]).size()!=4)return 2;
    for(int i=0;i<4;i++)a[i]=argv[1][i]-'0';
    if(argc>=3)limit_seconds=std::stod(argv[2]);
    for(int i=3;i<argc;i++){
        std::string option(argv[i]);
        if(option=="inventory")inventory=true;
        else if(option=="triples")triples=true;
        else if(option=="tips")use_tips=true;
        else if(option=="extra")extra_hall=true;
        else if(option=="residual")residual=true;
        else if(option=="swap")swapped=true;
        else if(option.rfind("split=",0)==0){
            if(std::sscanf(option.c_str(),"split=%d,%d,%d",&split_depth,&split_first,&split_last)!=3
               ||split_depth<1||split_depth>17||split_first<0||split_last<split_first)return 2;
        }
        else if(option.rfind("prefix=",0)==0)prefix=std::stoi(option.substr(7));
        else if(option.rfind("force=",0)==0){if(std::sscanf(option.c_str(),"force=%d,%d",&forced_p,&forced_q)!=2)return 2;}
        else if(option.rfind("layer=",0)==0)layer=std::stoi(option.substr(6));
        else if(option.rfind("start=",0)==0)start_root=std::stoi(option.substr(6));
        else if(option.rfind("stop=",0)==0)stop_root=std::stoi(option.substr(5));
        else if(option.rfind("skipprofile=",0)==0)skip_profile=std::stoi(option.substr(12));
        else if(option.rfind("profile=",0)==0)restrict_profile=std::stoi(option.substr(8));
        else return 2;
    }
    if(swapped&&(std::string(argv[1])!="0017"||(restrict_profile!=0&&restrict_profile!=2&&restrict_profile!=5)||forced_p>=0||start_root||stop_root!=999))return 2;
    initialize();
    std::cout<<"type="<<argv[1]<<" column-profiles="<<profiles.size()<<"\n"<<std::flush;
    if(split_depth>=0)std::cout<<"split="<<split_depth<<","<<split_first<<","<<split_last<<"\n"<<std::flush;
    auto d=precompute();
    if(triples)precompute_triples(d);
    std::vector<int> p(profiles.size());std::iota(p.begin(),p.end(),0);
    if(restrict_profile>=0)p={restrict_profile};
    if(skip_profile>=0)p.erase(std::remove(p.begin(),p.end(),skip_profile),p.end());
    solve(0,ALL,base,d,Hall(),p);status();if(inventory)return 0;
    if(layer>=0||prefix>=0){std::cout<<"layer_total="<<leaves<<"\n";return 0;}
    std::cout<<"status="<<(found?"witness":bounded?"incomplete":"excluded")<<"\n";
    return 0;
}
