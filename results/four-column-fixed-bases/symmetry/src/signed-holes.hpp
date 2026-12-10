#pragma once
#include "verifier.hpp"

// For a genuine rectangle let X be the deviation of the NW--SE
// inner product from its prescribed value. Its other diagonal has
// deviation -X. A grounded component or an odd parity cycle forces X=0.
struct PartialSignedClosure {
    int16_t parent[FourColumnClosure::max_rects], size[FourColumnClosure::max_rects];
    uint8_t flips[FourColumnClosure::max_rects],zero[FourColumnClosure::max_rects];
    int find(int a, int& parity) {
        while(a!=parent[a]) {
            int b=parent[a], c=parent[b];
            flips[a]^=flips[b];parent[a]=c;parity^=flips[a];a=c;
        }
        return a;
    }
    void merge(int a,int b,int required){
        int x=0,y=0;a=find(a,x);b=find(b,y);
        int delta=x^y^required;
        if(a==b) {if(delta)zero[a]=1;return;}
        if(size[a]<size[b]) std::swap(a,b);
        parent[b]=a;flips[b]=delta;size[a]+=size[b];zero[a]|=zero[b];
    }
    static int orientation(int p,int q) {
        return ((p>>2)<(q>>2))^((p&3)<(q&3));
    }
    ClosureResult check(const FourColumnClosure& g,const int *b,bool assume=false) {
        for(int i=0;i<=g.rects;i++){parent[i]=i;size[i]=1;flips[i]=zero[i]=0;}
        zero[0]=1;
        for(int t=1;t<=g.rects;t++)for(int x:g.corners[t])if(b[x]==-2){zero[t]=1;break;}
        int work[40],count=0;
        for(int a=0;a<g.cells;a++){
            int d=b[a];if(d<=a)continue;work[count++]=a;
            int t=g.component[a][d];
            if(assume || (t && b[(a&~3)+(d&3)]==((d&~3)+(a&3)))) zero[t]=1;
        }
        int prev;
        do {
            prev=count;
            // Each selected deficit 1-<v_a,v_b> is nonnegative. Two
            // opposite parities among deficits in a component force zero.
            uint8_t signs[FourColumnClosure::max_rects]{};
            for(int j=0;j<count;j++){
                int a=work[j],d=b[a],v=0;int t=find(g.component[a][d],v);
                signs[t]|=1u<<(v^orientation(a,d));
                if(signs[t]==3)zero[t]=1;
            }
            for(int i=0;i<count;) {
                int a=work[i],d=b[a],v=0;
                if(!zero[find(g.component[a][d],v)]){i++;continue;}
                for(int c=0;c<g.cells;c++) if(c!=a && c!=d) {
                    int t=g.component[a][c],w=g.component[d][c];
                    // Equal Gram entries have equal physical deviations.
                    merge(t,w,orientation(a,c)^orientation(d,c));
                }
                work[i]=work[--count];
            }
        }while(count && count<prev);
        ClosureResult r;r.unresolved=count;
        for(int t=1;t<=g.rects;t++)if(parent[t]==t && !zero[t]){
            r.components++;r.rectangles+=size[t];r.largest=std::max(r.largest,int(size[t]));
        }
        return r;
    }
};
