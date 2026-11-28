#include <bit>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
using W=std::uint64_t;
// Row elimination of an already selected square minor, from low to high pivot.
int main(int argc,char**argv){
    if(argc!=3)return 2;
    const int n=std::stoi(argv[1]), len=(n+63)/64;
    std::ifstream in(argv[2],std::ios::binary);
    std::vector<W> nz(std::size_t(n)*len),minus(std::size_t(n)*len),v(len),t(len);
    std::vector<bool> taken(n);
    for(int i=0;i<n;++i){
        in.read(reinterpret_cast<char*>(v.data()),len*sizeof(W));
        in.read(reinterpret_cast<char*>(t.data()),len*sizeof(W));
        if(!in)return 2;
        bool inserted=false;
        for(int block=0;block<len && !inserted;++block){
            while(v[block]){
                int bit=std::countr_zero(v[block]), p=64*block+bit;
                if(p>=n)return 2;
                bool sign=(t[block]>>bit)&1;
                auto *bp=&nz[std::size_t(p)*len],*bn=&minus[std::size_t(p)*len];
                if(!taken[p]){
                    taken[p]=true;
                    for(int j=block;j<len;++j){bp[j]=v[j];bn[j]=sign?(v[j]^t[j]):t[j];}
                    inserted=true;break;
                }
                // Opposite signs cancel. Equal signs add to the opposite sign in F3.
                for(int j=block;j<len;++j){
                    W a=v[j],b=bp[j],as=t[j],bs=sign?bn[j]:(bp[j]^bn[j]);
                    W both=a&b, same=both&~(as^bs);
                    t[j]=(as&~b)|(bs&~a)|(same&~as);
                    v[j]=(a^b)|same;
                }
            }
        }
        if(!inserted){std::cout<<"dependent row "<<i<<"\n";return 1;}
    }
    if(in.peek()!=std::char_traits<char>::eof())return 2;
    std::cout<<n<<" independent rows in the selected square minor over F3\n";
}
