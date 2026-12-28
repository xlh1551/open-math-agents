// Conditional outside enumeration. Compile with g++ -std=c++17 -O3 and -lgmpxx -lgmp.
// Read the sorted, grouped cost12-input.py rows. A nonzero exit status signals unresolved leaves or a resource cap.
// No coverage of the input rows or formal proof is asserted.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <set>
#include <string>
#include <cstdint>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using Z=mpz_class;
using Q=mpq_class;
using U=unsigned long;
using W=__uint128_t;
static_assert(sizeof(U)==8);
constexpr U unit=1UL<<62;
constexpr int S[5]={11,17,19,53,79};
Z pow2(unsigned n){return Z(1)<<n;}
int bits(const Z& v){return v<=1?0:mpz_sizeinbase(Z(v-1).get_mpz_t(),2);}
int hcap(int k){
    assert(k>=8&&k<=15);
    return (((1564160*16)>>k)-70)/16;
}
U down(U x,U p){return U(W(x)*p/(p+1));}
U up(U x,U p){return U((W(x)*p+p)/(p+1));}
struct Entry{int p,c;vector<int> need;};
constexpr int L=22000;
// These tests are necessary for the generated candidate to be prime.
// A pseudoprime may pass. Keeping it enlarges the continuation search.
bool screen(U p){
    assert(p>47);
    for(U q : {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47})
        if(p%q==0)return false;
    Z z,base=2,modulus=p;
    mpz_powm_ui(z.get_mpz_t(),base.get_mpz_t(),p-1,modulus.get_mpz_t());
    return z==1;
}
U limit=30000000;
struct Trial{
    bool low;
    array<int,5> h;
    set<int> ban;
    vector<set<int>> options;
    vector<U> masks;
    vector<Entry> items;
    vector<vector<U>> dp;
    vector<int> chosen;
    vector<char> freechild;
    int m=0, budget=0;
    Q target;
    U lower,upper;
    int forced=0;
    U nodes=0,leaves=0,adaptive=0,steps=0,open=0,aborts=0;
    void prepare(){
        Z M=1;
        int sum=0;
        for(int i=0;i<5;i++){
            assert(0<=h[i]&&h[i]<=12);
            sum+=h[i];
            for(int a=0;a<h[i];++a) M*=S[i];
        }
        assert(sum==12);
        m=bits(M);
        assert(M<pow2(m)&&2*M>pow2(m));
        budget=m-5-6*low;
        target=Q(M,pow2(m));
        if(low)target*=Q(128,121);
        target.canonicalize();
        assert(target>0&&target<1);
        // Rigorous directed rounding for the prefix tests.
        lower=Z(target.get_num()*unit/target.get_den()).get_ui();
        upper=lower+2; // strictly exceeds 2^62 U (1+2^-500)
        assert(Q(lower,unit)<=target && Q(upper,unit)>target*(1+Q(1,pow2(500))));
        if(low){ban.insert(31);ban.insert(61);}
        vector<int> sp(L+1),idx(L+1,-1);
        for(int p=2;p<=L;p++)if(!sp[p])for(int a=p;a<=L;a+=p)if(!sp[a])sp[a]=p;
        for(int p=7;p<L;p+=6){
            if(sp[p]!=p || ban.count(p) || find(begin(S),end(S),p)!=end(S))continue;
            if(low&&(p+1)%11==0&&p!=43&&p!=373)continue;
            int x=p+1,c=__builtin_ctz(x); x>>=c;
            for(int s:S)while(x%s==0)x/=s;
            vector<int> required;
            while(x>1){
                int q=sp[x];
                if(idx[q]<0||(x/q)%q==0)break;
                required.push_back(idx[q]);
                x/=q;
            }
            if(x!=1)continue;
            idx[p]=int(items.size());
            items.push_back({p,c,required});
        }
        freechild.resize(items.size());
        for(const auto& a:items){
            U mask=0;
            for(int i=0;i<int(options.size());i++)if(!options[i].count(a.p))mask|=1UL<<i;
            masks.push_back(mask);
        }
        // The uniform reserve at w=66 forces eleven factors at least 2^28.
        assert(m<=66 && budget>=11 && 66+28*51<=hcap(10));
        assert((target.get_den()<<((budget-10)*28))<=pow2(hcap(10)));
        forced=11;
        dp.assign(items.size()+1,vector<U>(budget+1));
        U base=unit;
        for(int i=0;i<forced;i++)base=down(base,1UL<<28);
        for(int j=forced;j<=budget;j++){dp.back()[j]=base;base=down(base,L);}
        for(int i=int(items.size())-1;i>=0;--i){
            auto& a=items[i];
            for(int j=forced;j<=budget;j++){
                U x=dp[i+1][j];
                if(j>=forced+a.c)x=min(x,down(dp[i+1][j-a.c],a.p));
                dp[i][j]=x;
            }
        }
    }
    void absorb(int j,U p0,const Q& z,vector<U>& allowed){
        if(aborts)return;
        if(++adaptive>limit){aborts++;return;}
        assert(z>1);
        int db=bits(z.get_num());
        Z num=z.get_num()<<500;
        Z den=(z.get_den()<<500)+z.get_den();
        if(p0>U(j)&&num*(p0-j)>den*p0)return;
        // z = r/U. Use the strongest applicable count and a dyadic R.
        for(int k=15;k>=8;k--){
            int h=hcap(k);
            if(h<db)continue;
            if(j<=k)return;
            int t=min(120,(h-db)/(j-k));
            Z R=pow2(t);
            if(R<p0)continue;
            int c=j-k-1;
            if(p0+1>U(c) && num*(p0+1-c)*(R-k-1)>den*(p0+1)*R)return;
            if(num*(R-j)<=den*R)continue;
            if(!c)return;
            // Least unselected p is below R. kdn_gap and the strict lower ratio test.
            Z lo=z.get_den()/(z.get_num()-z.get_den())+1;
            if(lo<p0)lo=p0;
            Z right=num*(R-k-1);
            Z high=c*right/(right-den*R)-1;
            if(high>=R)high=R-1;
            if(lo>high)return;
            if(high>=Z(unit) || c>18){if(open==0)cerr<<"Gap limit j="<<j<<" bits="<<db<<" c="<<c<<" lo="<<lo<<" hi="<<high<<endl; open++;return;}
            U bottom=lo.get_ui()+1,top=high.get_ui()+1;
            int n=allowed.size();
            for(int a=1;a<=c;a++){
                vector<int> used;
                auto gen=[&](auto&& self,U x,int i)->void {
                    if(aborts)return;
                    if(++steps>limit*10){aborts++;return;}
                    if(x>=bottom && x<=top && x%6==2 && screen(x-1) && !(low && x%11==0)){
                        U p=x-1;
                        Q next=z*Q(p,x);
                        vector<U> fresh;
                        for(int u=0;u<n;u++)if(!binary_search(used.begin(),used.end(),u))fresh.push_back(allowed[u]);
                        fresh.push_back(p);
                        absorb(j-a,p+1,next,fresh);
                    }
                    for(;i<n;i++){
                        U q=allowed[i];
                        if(q>top/x)continue;
                        if(i<5)self(self,x*q,i);
                        else{used.push_back(i);self(self,x*q,i+1);used.pop_back();}
                    }
                };
                gen(gen,1UL<<a,0);
            }
            return;
        }
        open++;
    }
    void dfs(int i,int j,U lo,U hi,U mask){
        if(aborts)return;
        if(++nodes>limit){aborts++;return;}
        if(hi<=lower || W(lo)*dp[i][j]>W(upper)*unit)return;
        if(i==int(items.size())){
            leaves++;
            Z num=target.get_den(),den=target.get_num();
            vector<U> allowed(begin(S),end(S));
            for(int a:chosen){int p=items[a].p;num*=p;den*=p+1;if(freechild[a])allowed.push_back(p);}
            if(num<=den)return;
            Q z(num,den);z.canonicalize();
            absorb(j,L,z,allowed);
            return;
        }
        auto& a=items[i];
        dfs(i+1,j,lo,hi,mask);
        mask&=masks[i];if(!mask)return;
        if(aborts||j<forced+a.c)return;
        for(int x:a.need)if(!freechild[x])return;
        for(int x:a.need)freechild[x]=0;
        freechild[i]=1;chosen.push_back(i);
        dfs(i+1,j-a.c,down(lo,a.p),up(hi,a.p),mask);
        chosen.pop_back();freechild[i]=0;
        for(int x:a.need)freechild[x]=1;
    }
};
int main(){
    int row=0;
    U unfinished=0;
    bool low;
    vector<Trial> rows;
    while(cin>>low){
        Trial a;
        a.low=low;
        for(int& x:a.h)cin>>x;
        int n;cin>>n;assert(n>=0&&n<100);
        for(int i=0,x;i<n;i++){cin>>x;a.ban.insert(x);}
        assert(cin);
        if(rows.empty() || rows.back().h!=a.h ||
            rows.back().low!=a.low || rows.back().options.size()>=63)rows.push_back(a);
        auto& target=rows.back();
        target.options.push_back(a.ban);
        for(auto itr=target.ban.begin();itr!=target.ban.end();){
            if(!a.ban.count(*itr))itr=target.ban.erase(itr);else ++itr;
        }
    }
    for(auto& a:rows){
        low=a.low;
        a.prepare();
        a.dfs(0,a.budget,unit,unit,(1UL<<a.options.size())-1);
        cout<<++row<<" "<<low<<" "<<a.m<<" "<<a.items.size()<<" "<<a.forced<<" "<<a.nodes<<" "<<a.leaves<<" "<<a.adaptive<<" "<<a.steps<<" "<<a.open<<" "<<a.aborts<<endl;
        unfinished+=a.open+a.aborts;
    }
    assert(row==22&&cin.eof());
    return unfinished?1:0;
}
