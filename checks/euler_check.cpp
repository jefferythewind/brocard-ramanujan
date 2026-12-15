// Independent finite check. Compile with any C++17 compiler.
// A survivor must pass Euler's criterion at each successive prime.
#include <cstdint>
#include <iostream>
#include <vector>
#include <numeric>
using N = std::uint64_t;
static bool prime(N p) {
    for (N j=2; j*j<=p; ++j) if (p%j==0) return false;
    return p>1;
}
static N power(N x,N n,N p) {
    N y=1;
    while(n) {
        if (n%2) y=y*x%p;
        x=x*x%p;
        n/=2;
    }
    return y;
}
int main(){
    constexpr N cutoff=1000000;
    std::vector<N> live(cutoff);
    std::iota(live.begin(), live.end(), N(1));
    const std::vector<N> expected{4,5,7};
    unsigned steps=0;
    for(N p=2000001; p<2100000 && live!=expected; p+=2){
        if(!prime(p)) continue;
        std::vector<N> next;
        N f=1,k=1;
        for(N n:live){
            while(k<=n){ f=f*k%p; ++k; }
            if(power((f+1)%p,(p-1)/2,p)!=p-1) next.push_back(n);
        }
        live.swap(next);
        std::cout<<++steps<<"  "<<p<<"  "<<live.size()<<"\n";
    }
    if(live!=expected) return 1;
    N roots[]={5,11,71};
    for(unsigned i=0; i<3; ++i){
        N f=1;
        for(N k=2;k<=live[i];k++) f*=k;
        if(f+1!=roots[i]*roots[i])return 2;
        std::cout<<"n="<<live[i]<<", m="<<roots[i]<<"\n";
    }
}
