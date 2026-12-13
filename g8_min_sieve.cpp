// Descent and one exceptional step for possible minima, 3e7..10^12.
// Compile with g++ -O3 -fopenmp -std=c++17 g8_min_sieve.cpp -o g8_min_sieve
#include <algorithm>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <omp.h>
using U=std::uint64_t;
using W=unsigned __int128;
static void verify(bool ok,int line) {
    if (!ok) { std::fprintf(stderr,"failed at line %d\n",line); std::abort(); }
}
#define require(cond) verify((cond),__LINE__)
constexpr U A=30000000, M=1000000000000, B=1000000000000000000ULL;
constexpr int K=28, J=12;
constexpr U L=U(1)<<K, cut=1000000000000000ULL;
constexpr W safe=W(1)<<125;
struct Jump { U scale, base; };
Jump table[1<<J];
U pow3[K+1];
struct Leaf { U rem, scale, base; };
std::vector<Leaf> leaves;
U dropped=0;
// For n=r+2^t*k, T^t(n)=base+scale*k. No early exceptional successor exceeds B.
void split(int t,U r,U scale,U base) {
    U mod=U(1)<<t;
    if (scale<mod && A*(mod-scale)>pow3[t]) {
        // T^t(n) <= (scale*n+3^t)/2^t < n.
        dropped+=L/mod;
        return;
    }
    if (t==K) {
        leaves.push_back({r,scale,base});
        return;
    }
    for (U bit=0;bit<=1;++bit) {
        U y=base+bit*scale;
        split(t+1,r+bit*mod,scale*(y&1?3:1),y&1?(3*y+1)/2:y/2);
    }
}
W step(W y) {
    require(y<safe);
    return y&1?(3*y+1)/2:y/2;
}
struct Stats {
    U seen=0, high=0;
    unsigned depth=0, back=0;
    void combine(const Stats &z) {
        seen+=z.seen; high+=z.high;
        depth=std::max(depth,z.depth); back=std::max(back,z.back);
    }
    void slow(U n,U &y,unsigned &k) {
        W z=y;
        while (z>=cut) {
            require(k<10000 && z<safe);
            if (3*z+3>2*W(B)) {
                for (W e : {(z&1)?(z-1)/2:3*z/2,(z&1)?(3*z+3)/2:3*z/2+1}) {
                    if (e<=B) continue;
                    ++high;
                    unsigned b=0;
                    while (e>B) {
                        require(b++<10000);
                        e=step(e);
                    }
                    back=std::max(back,b);
                }
            }
            z=step(z); ++k;
        }
        y=U(z);
        require(n<cut);
    }
    void run(const Leaf &p) {
        U k0=(A+L-1-p.rem)/L;
        for (U k=k0; p.rem+k*L<=M; ++k) {
            U n=p.rem+k*L, y=p.base+k*p.scale;
            ++seen;
            unsigned t=K;
            while (y>=n) {
                if (y>=cut) { slow(n,y,t); continue; }
                require(t<10000);
                const auto &j=table[y% (1<<J)];
                y=(y>>J)*j.scale+j.base;
                t+=J;
            }
            depth=std::max(depth,t);
        }
    }
};
int main() {
    pow3[0]=1;
    for (int i=1;i<=K;++i) pow3[i]=3*pow3[i-1];
    // T^i(n)+1 <= (3/2)^i (n+1) also bounds single exceptional successors
    // via successor <= 3*(T^i(n)+1)/2.
    require(W(M+1)*pow3[K] <= W(B)*L);
    require(W(cut)*pow3[J] <= W(B)*(U(1)<<J));
    for (U r=0;r<(1<<J);++r) {
        U x=r,s=1;
        for (int i=0;i<J;++i) { s*=x&1?3:1; x=U(step(x)); }
        table[r]={s,x};
    }
    split(0,0,1,0);
    require(leaves.size()+dropped==L);
    std::printf("residues dropped=%llu retained=%llu\n",(unsigned long long)dropped,
                (unsigned long long)leaves.size()); std::fflush(stdout);
    Stats s;
    #pragma omp parallel num_threads(6)
    {
        Stats x;
        #pragma omp for schedule(dynamic,32)
        for (int i=0;i<int(leaves.size());++i) x.run(leaves[i]);
        #pragma omp critical
        s.combine(x);
    }
    std::printf("retained starts=%llu high successors=%llu depth=%u back=%u\n",
        (unsigned long long)s.seen,(unsigned long long)s.high,s.depth,s.back);
    require(s.depth<20000 && s.back<20000);
}
