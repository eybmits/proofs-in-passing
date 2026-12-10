#include "knowledge.hpp"
#include <algorithm>
#include <cstdlib>
#include "signed-holes.hpp"
#include <iostream>
#include <vector>

// The 36 unoccupied base cells form twelve 3-cycles. A commuting
// fixed-point-free involution pairs two cycles with one of three shifts.
struct Three{
    Grid g;std::array<std::array<int,3>,12> orb{};
    long long leaves=0,passed=0;int best=10000;
    bool signed_mode=std::getenv("Z14_SIGNED")!=nullptr;
    PartialSignedClosure signs;FourColumnClosure geometry{14};
    void rec(unsigned active){
        if(signed_mode&&active&&__builtin_popcount(active)<=8&&!signs.check(geometry,g.data()).accepted())return;
        if(!active){leaves++;int e=signed_mode?signs.check(geometry,g.data()).rectangles:Knowledge().check(g,0);best=std::min(e,best);if(!e)passed++;return;}
        int a=__builtin_ctz(active);active^=1u<<a;
        for(unsigned bits=active;bits;bits&=bits-1){int b=__builtin_ctz(bits);
            for(int shift=0;shift<3;shift++){for(int k=0;k<3;k++){
                int p=orb[a][k],q=orb[b][(k+shift)%3];g[p]=q;g[q]=p;}
                rec(active^(1u<<b));for(int k=0;k<3;k++)g[orb[a][k]]=g[orb[b][k]]=-2;}
        }
    }
    void run(int a,int t){
        std::vector<std::pair<int,int>> labels; // row mask, sheet
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)labels.emplace_back((1<<i)|(1<<j),0);
        for(int i=0;i<4;i++)for(int j=0;j<(i==3?8-3*a:a);j++)labels.emplace_back(1<<i,j);
        auto C=[](int i){return i==3?3:(i+1)%3;};
        auto next=[&](int p){auto [m,s]=labels[p/4];int k=0;
            for(int c=0;c<4;c++)if(m&(1<<c))k|=1<<C(c);
            if(m==8&&s<3*t)s=3*(s/3)+(s%3+1)%3;
            auto it=std::find(labels.begin(),labels.end(),std::make_pair(k,s));
            if(it==labels.end())std::abort();
            return 4*int(it-labels.begin())+C(p%4);
        };
        bool used[56]{};g.fill(-1);int idx=0;
        for(int p=0;p<56;p++)if(!(labels[p/4].first&(1<<(p%4)))&&!used[p]){
            int q=next(p),r=next(q);if(p==q||next(r)!=p||idx>=12)std::abort();
            orb[idx++]={p,q,r};g[p]=g[q]=g[r]=-2;used[p]=used[q]=used[r]=true;}
        if(idx!=12)std::abort();rec(4095);
        std::cout<<a<<" "<<t<<" "<<leaves<<" "<<passed<<" "<<best<<std::endl;
    }
};
int main(){for(int a=0;a<3;a++)for(int t=0;t<=(8-3*a)/3;t++){Three v;v.run(a,t);} }
