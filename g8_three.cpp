// Exhaust the first three exceptional steps from a minimum in [30000,15000000).
// Depends on the 5310 ordinary-step bound in g8_two_arcs.cpp.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
using U = std::uint64_t;
using W = unsigned __int128;
constexpr U B=U(1)<<32, A=30000, M=14999999;
constexpr int J=10;
constexpr W safe=W(1)<<124;
constexpr unsigned cap=4096;
void verify(bool ok, int line) {
    if (!ok) { std::fprintf(stderr,"failed at line %d\n",line); std::abort(); }
}
#define CHECK(cond) verify((cond),__LINE__)
struct Jump { U mult, add; };
Jump table[1<<J];

inline W step(W x) {
    CHECK(x<safe);
    return x&1 ? (3*x+1)/2 : x/2;
}
inline W neg(W x) {return x&1 ? (x-1)/2 : 3*x/2;}
inline W pos(W x) {return x&1 ? (3*x+3)/2 : 3*x/2+1;}

// Include both choices at each exceptional step, with no sign restriction.
struct Search {
    U starts=0, high=0;
    unsigned depth0=0,depth1=0,depth2=0,back=0;
    void absorb(const Search &s) {
        starts+=s.starts; high+=s.high;
        depth0=std::max(depth0,s.depth0);
        depth1=std::max(depth1,s.depth1);
        depth2=std::max(depth2,s.depth2);
        back=std::max(back,s.back);
    }
    void checkLast(W y) {
        if (y<=B) return;
        ++high;
        unsigned k=0;
        while (y>B) {
            CHECK(y<safe && k<cap);
            if (y < (W(1)<<108)) {
                const auto &j=table[U(y)% (1<<J)];
                y=(y>>J)*j.mult+j.add;
                k+=J;
            } else {
                y=step(y); ++k;
            }
        }
        CHECK(k<=cap);
        back=std::max(back,k);
    }
    void scan2(U m, W x) {
        unsigned k=0;
        while (x>=m) {
            CHECK(k++<cap && x<safe);
            if (3*x+3>2*W(B)) {
                checkLast(neg(x));
                checkLast(pos(x));
            }
            x=step(x);
        }
        depth2=std::max(depth2,k);
    }
    void scan1(U m,W x) {
        unsigned k=0;
        while (x>=m) {
            CHECK(k++<cap && x<safe);
            scan2(m,neg(x));
            scan2(m,pos(x));
            x=step(x);
        }
        depth1=std::max(depth1,k);
    }
    void run(U m) {
        unsigned k=0;
        ++starts;
        for (W x=m;x>=m;x=step(x)) {
            CHECK(k++<cap && x<safe);
            scan1(m,neg(x));
            scan1(m,pos(x));
        }
        depth0=std::max(depth0,k);
    }
};

int main(int argc, char** argv) {
    U low=argc>1?std::strtoull(argv[1],nullptr,10):A;
    U high=argc>2?std::strtoull(argv[2],nullptr,10):M;
    CHECK(low>=A && high<=M && low<=high);
    for (U i=0;i<(1<<J);++i) {
        U y=i,s=1;
        for(int t=0;t<J;++t) {s*=y&1?3:1;y=U(step(y));}
        table[i]={s,y};
    }
    Search all;
    for (U start=low; start<=high; start+=5000000) {
        U end=std::min(high+1,start+5000000);
        #pragma omp parallel num_threads(6)
        {
            Search part;
            #pragma omp for schedule(dynamic,256)
            for (U m=start;m<end;++m) part.run(m);
            #pragma omp critical
            all.absorb(part);
        }
        CHECK(all.starts==end-low);
        std::printf("range=%llu..%llu starts=%llu depths=%u,%u,%u back=%u high=%llu\n",
            (unsigned long long)low,(unsigned long long)(end-1),(unsigned long long)all.starts,
            all.depth0,all.depth1,all.depth2,all.back,(unsigned long long)all.high);
        std::fflush(stdout);
    }
    CHECK(4*cap+5310 < 75235);
}
