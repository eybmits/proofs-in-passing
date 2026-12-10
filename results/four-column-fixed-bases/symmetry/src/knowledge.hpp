#pragma once
#include <array>
#include <cstdint>
#include <utility>
using Grid = std::array<int,56>; // singleton=-1, otherwise row-major mate

struct Knowledge {
    uint16_t masks[7][14]{};
    static constexpr int color[4][4]={{6,0,1,2},{0,6,3,4},{1,3,6,5},{2,4,5,6}};
    Knowledge(){
        for(int t=0;t<7;t++)for(int i=0;i<14;i++)masks[t][i]=t==6?16383:1<<i;
    }
    void add(int t,int i,int set){
        int bits=set&~masks[t][i];
        masks[t][i]|=set;
        while(bits){int j=__builtin_ctz(bits); bits&=bits-1; masks[t][j]|=1<<i;}
    }
    int check(const Grid& g,int penalty=10,bool holes=false){
        if(holes){
            int live[4]={};
            for(int p=0;p<56;p++)if(g[p]!=-2)live[p%4]|=1<<(p/4);
            for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){
                int both=live[a]&live[b];
                for(int i=0;i<14;i++)masks[color[a][b]][i]=((both>>i)&1)?((16383^both)|(1<<i)):16383;
            }
        }
        std::array<std::pair<int,int>,18> pairs;
        int n=0;
        for(int p=0;p<56;p++)if(g[p]>p){
            int q=g[p]; pairs[n++]={p,q};
            if(g[(p&~3)+(q%4)]==(q&~3)+(p%4))
                add(color[p%4][q%4],p/4,1<<(q/4));
        }
        bool again=true;
        while(again){
            again=false;
            for(int k=0;k<n;k++){ auto [p,q]=pairs[k];
                int i=p/4,j=q/4,a=p%4,b=q%4;
                if(!(masks[color[a][b]][i]&(1<<j)))continue;
                for(int c=0;c<4;c++){
                    int u=color[a][c],v=color[b][c];
                    int x=masks[u][i],y=masks[v][j];
                    if(x!=y){ add(u,i,y); add(v,j,x); again=true; }
                }
            }
        }
        int missed=0,unresolved=0;
        for(int t=0;t<6;t++)for(int i=0;i<14;i++)missed+=14-__builtin_popcount(masks[t][i]);
        for(int k=0;k<n;k++){auto [p,q]=pairs[k];unresolved+=!(masks[color[p%4][q%4]][p/4]&(1<<(q/4)));}
        return missed/2+penalty*unresolved;
    }
};
