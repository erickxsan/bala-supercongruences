#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
// Half of the digit sum, pairing j with p-1-j by reflection.
// Precompute 1/j with the Euclidean recurrence; floating reciprocal
// estimates only the quotient. Integral comparisons fix it exactly.
struct Mod {
    uint64_t p;
    double inv;
    uint64_t operator()(uint64_t a) const {
        uint64_t q=uint64_t(double(a)*inv);
        uint64_t b=q*p;
        if(b>a) b-=p;
        uint64_t z=a-b;
        return z>=p ? z-p : z;
    }
};
int main() {
    constexpr int limit=500000;
    std::vector<bool> composite(limit+1);
    std::vector<int> primes;
    for(int n=2;n<=limit;n++) if(!composite[n]) {
        if(n>=7) primes.push_back(n);
        for(long long j=1LL*n*n;j<=limit;j+=n) composite[j]=true;
    }
    int zeros=0;
    #pragma omp parallel for schedule(dynamic,4) num_threads(4) reduction(+:zeros)
    for(size_t k=0;k<primes.size();k++) {
        unsigned p=primes[k], end=p/2;
        Mod mod{p,1./p};
        std::vector<unsigned> inv(end+1); inv[1]=1;
        uint64_t now=1, before=0;
        int64_t sum=2;
        for(unsigned j=1;j<=end;j++) {
            if(j>1) inv[j]=p-mod(uint64_t(p/j)*inv[p%j]);
            uint64_t a=inv[j], b=(p+1-a)%p;
            uint64_t val=mod(mod(11*b+3*a*a)*now+mod(b*b)*before);
            before=now; now=val;
            int64_t term=(j==end?1:2)*int64_t(val*val);
            sum+=j%2 ? -term : term;
        }
        if(sum%p==0) { std::printf("zero %u\n",p); zeros++; }
    }
    std::printf("%zu primes; %d zeros\n",primes.size(),zeros);
    return zeros!=0;
}
