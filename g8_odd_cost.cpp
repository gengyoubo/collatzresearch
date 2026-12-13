// Bound odd reciprocal sums of all ordinary T-segments from [15e6, 491520000).
// Ceil weights in units of 2^-40. Uses the ordinary descent bound of g8_two_arcs.cpp.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
using U=std::uint64_t;
constexpr U A=15000000, Y=491520000, scale=U(1)<<40;
constexpr unsigned limit=5310;
constexpr U safe=U(1)<<62;
int main(){
    U best=0, seen=0;
    unsigned longest=0;
    #pragma omp parallel for num_threads(5) schedule(dynamic,65536) reduction(max:best,longest) reduction(+:seen)
    for (U n=A+1;n<Y;n+=2) {
        U s=0;
        unsigned steps=0;
        for (U x=n; x>=A;) {
            if (x>=safe || ++steps>limit) std::abort();
            // x is odd. Remove every factor of two before the next odd input.
            s+=1+(scale-1)/x;
            x=3*x+1;
            x>>=__builtin_ctzll(x);
        }
        ++seen;
        if (s>best) best=s;
        if (steps>longest) longest=steps;
    }
    std::printf("starts=%llu max_cost=%llu max_odd_steps=%u\n",
        (unsigned long long)seen,(unsigned long long)best,longest);
    if (seen!=(Y-A)/2) std::abort();
}
