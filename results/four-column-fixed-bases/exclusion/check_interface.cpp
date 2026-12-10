#define main search_program_main
#include "type_search.cpp"
#undef main
int main(int argc,char **argv){
    if(argc!=2)return 2;
    for(int i=0;i<4;i++)a[i]=argv[1][i]-'0';
    initialize();
    int k;
    extra_hall=true;
    while(std::cin>>k){
        word occ=base,remaining=ALL; Hall h; bool hall=true;
        for(int i=0,p,q;i<k;i++){
            std::cin>>p>>q;
            int x=free_index[p],y=free_index[q];
            if(p==q||(base&(bit(p)|bit(q)))||!(remaining&bit(x))||!(remaining&bit(y)))return 3;
            int e=edgeid[x][y];picked[i]=e;mix(e,true);
            if(!h.add(e))hall=false;
            remaining&=~(bit(x)|bit(y));occ|=cbits[e];
        }
        bool ac=closure(occ,k); Domains dom;dom.fill(ALL);
        bool tips=tip_domains(remaining,dom);
        std::cout<<ac<<" "<<hall<<" "<<tips<<" ";
        int blocked=0,unsafe=0;
        if(tips&&ac&&k<18){
            for(word d=remaining;d;d&=d-1){
                int x=lowest(d);
                for(word w=remaining&~dom[x]&~(bit(x+1)-1);w;w&=w-1){
                    int y=lowest(w),e=edgeid[x][y];blocked++;
                    picked[k]=e;mix(e,true);
                    if(closure(occ|cbits[e],k+1))unsafe++;
                    mix(e,false);
                }
            }
        }
        std::cout<<blocked<<" "<<unsafe<<"\n";
        for(int i=0;i<k;i++)mix(picked[i],false);
    }
}
