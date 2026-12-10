#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <vector>

// Four columns. Cells are zero-based, row-major. mate[p] is -1 for a
// singleton (one-edge), -2 for a hole, and the partner's cell otherwise.
struct ClosureResult {
    int unresolved = 0;
    int components = 0;      // ungrounded components of rectangle diagonals
    int rectangles = 0;      // their total number of rectangles
    int largest = 0;
    int missing(int level = 0) const {
        if (level == 1) return unresolved * 16 + rectangles;
        if (level == 2) return unresolved * 8 + components * 4 + rectangles;
        return unresolved * 12 + components * 2 + rectangles;
    }
    bool accepted() const { return !unresolved && !components; }
};
struct FourColumnClosure {
    static constexpr int max_cells = 80, max_rects = 1141;
    int cells, rects = 0;
    int component[max_cells][max_cells]{};
    std::array<int,4> corners[max_rects]{};
    int16_t parent[max_rects]{};
    int16_t size[max_rects]{};
    explicit FourColumnClosure(int rows): cells(4*rows) {
        if (rows < 2 || rows > 20) throw std::invalid_argument("unsupported rows");
        for (int i=0;i<rows;i++) for (int k=i+1;k<rows;k++) {
            for (int j=0;j<4;j++) for (int l=j+1;l<4;l++) {
                int a=4*i+j, b=4*k+l, c=4*i+l, d=4*k+j;
                ++rects;
                corners[rects]={a,b,c,d};
                component[a][b]=component[b][a]=component[c][d]=component[d][c]=rects;
            }
        }
    }
    int find(int x) {
        while (parent[x]!=x) {x=parent[x]=parent[parent[x]];}
        return x;
    }
    void merge(int a, int b) {
        a=find(a); b=find(b);
        if (a==b) return;
        // Zero always represents the grounded component.
        if (b==0 || (a!=0 && size[a]<size[b])) std::swap(a,b);
        parent[b]=a; size[a]+=size[b];
    }
    ClosureResult check(const int *mate, bool has_holes=false, bool assume_all_pairs=false) {
        for(int i=0;i<=rects;i++){parent[i]=i;size[i]=1;}
        if (has_holes) {
            for(int t=1;t<=rects;t++) for(int p:corners[t])
                if(mate[p]==-2){parent[t]=0;break;}
        }
        int pending[max_cells/2], count=0;
        for(int a=0;a<cells;a++) {
            int b=mate[a]; if(b<=a) continue;
            pending[count++]=a;
            int t=component[a][b];
            if(assume_all_pairs && t) parent[t]=0;
            if (t && mate[(a&~3)+(b&3)] == ((b&~3)+(a&3))) parent[t]=0;
        }
        // Each rectangle is one knowledge component shared by its two
        // diagonals. A certified pair makes its two representatives
        // interchangeable against each third occupied cell.
        int previous;
        do {
            previous=count;
            int i=0;
            while (i<count) {
                int a=pending[i], b=mate[a];
                if (!assume_all_pairs && find(component[a][b])!=0) {i++; continue;}
                for (int c=0;c<cells;c++) {
                    if (c!=a && c!=b && (!has_holes || mate[c]!=-2))
                        merge(component[a][c],component[b][c]);
                }
                pending[i]=pending[--count];
            }
        } while(count && count<previous);
        ClosureResult result;
        result.unresolved=count;
        for(int x=1;x<=rects;x++) if(parent[x]==x){
            result.components++;
            result.rectangles+=size[x];
            result.largest=std::max(result.largest, int(size[x]));
        }
        return result;
    }
};
