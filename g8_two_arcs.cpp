// Arithmetic certificate for two separated exceptional steps in G8.1.
// g++ -O3 -std=c++17 -fopenmp g8_two_arcs.cpp -o g8_two_arcs
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
using U = std::uint64_t;
constexpr U low = 30000, M = 122879999, B = U(1)<<32;
constexpr U safe = (U(1)<<62);
constexpr unsigned limit = 4096;
static void verify(bool ok,int line) {
    if (!ok) { std::fprintf(stderr,"failed at line %d\n",line); std::abort(); }
}
#define require(cond) verify((cond),__LINE__)
static U T(U n) {
    require(n < safe);
    return n&1 ? (3*n+1)/2 : n/2;
}

struct Stats {
    U covered=0, high=0, peak=0;
    unsigned depth=0, back=0;
    void merge(const Stats &s) {
        covered+=s.covered; high+=s.high;
        peak=std::max(peak,s.peak);
        depth=std::max(depth,s.depth);
        back=std::max(back,s.back);
    }
    // At an exceptional step allow either sign, including j=2.
    // Check every exceptional successor outside the verified ordinary range.
    void check(U n) {
        require(n<safe);
        for (U y : { (n&1) ? (n-1)/2 : 3*n/2, (n&1) ? (3*n+3)/2 : 3*n/2+1 }) {
            if (y<=B) continue;
            ++high;
            unsigned k=0;
            unsigned __int128 z=y;
            while (z>B) {
                require(k++<limit);
                require(z<(static_cast<unsigned __int128>(1)<<126));
                z=z&1 ? (3*z+1)/2 : z/2;
            }
            back=std::max(back,k);
        }
    }
};

// A node represents the multiset of current values a+i*d, 0<=i<count.
// Distinct paths need not have distinct images across different nodes.
struct Node { U a,d,count; unsigned time; };
static void visit(Node node, U floor, bool shocks, Stats &s, std::vector<Node>* jobs) {
    auto [a,d,count,time]=node;
    require(count>0 && a>0 && a<safe && d>0 && d%2==1);
    if (jobs && time==12) { jobs->push_back(node); return; }
    if (count==1) {
        while (a>=floor) {
            require(time++<limit);
            if (shocks && a>(2*B-3)/3) s.check(a);
            s.peak=std::max(s.peak,a);
            a=T(a);
        }
        s.depth=std::max(s.depth,time);
        ++s.covered;
        return;
    }
    require(d<safe && count-1 <= (safe-1-a)/d);
    U hi=a+(count-1)*d;
    if (hi<floor) {
        s.depth=std::max(s.depth,time);
        s.covered+=count;
        return;
    }
    require(time<limit);
    s.peak=std::max(s.peak,hi);
    if (shocks && hi>(2*B-3)/3) {
        for (U i=count; i>0; --i) {
            U n=a+(i-1)*d;
            if (n<=(2*B-3)/3) break;
            s.check(n);
        }
    }
    // Even and odd indices have constant value parity within each child.
    for (U r=0; r<2; ++r) {
        U start=a+r*d;
        visit({T(start), (start&1)?3*d:d, (count+1-r)/2, time+1},floor,shocks,s,jobs);
    }
}

int main() {
    unsigned total=0, first=0, extra=0;
    U covered=0;
    for (U lo=low; lo<=B; lo*=2) {
        U hi=std::min(2*lo-1,B);
        bool shocks=lo<=M;
        Stats s;
        std::vector<Node> jobs;
        visit({lo,1,hi-lo+1,0},lo,shocks,s,&jobs);
        #pragma omp parallel num_threads(6)
        {
            Stats local;
            #pragma omp for schedule(dynamic,8)
            for (int i=0; i<int(jobs.size()); ++i)
                visit(jobs[i],lo,shocks,local,nullptr);
            #pragma omp critical
            s.merge(local);
        }
        require(s.covered==hi-lo+1);
        covered+=s.covered;
        total+=s.depth;
        if (shocks) first=std::max(first,s.depth);
        extra=std::max(extra,s.back);
        std::printf("%llu..%llu depth=%u high=%llu back=%u peak=%llu\n",
            (unsigned long long)lo,(unsigned long long)hi,s.depth,(unsigned long long)s.high,
            s.back,(unsigned long long)s.peak);
        std::fflush(stdout);
    }
    require(covered==B-low+1);
    std::printf("ordinary=%u first=%u extra=%u covered=%llu\n",total,first,extra,
        (unsigned long long)covered);
    require(first < 24726 && total+extra <= 24726);
}
