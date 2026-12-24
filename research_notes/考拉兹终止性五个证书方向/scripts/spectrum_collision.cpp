// Fast search for k-spectrum collisions n ->+ m = T^i(n) (with an odd step) whose padded
// canonical strings c<bits after leading 1>d have equal multisets of length-k windows.
// Usage: spectrum_collision kmin kmax Nmax
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
typedef unsigned long long u64;

static string canon(u64 n) {
    string s = "c";
    int L = 63 - __builtin_clzll(n);
    for (int i = L - 1; i >= 0; --i) s += ((n >> i) & 1) ? 'b' : 'a';
    s += 'd';
    return s;
}
static vector<string> spec(const string& s, int k) {
    string p = string(k - 1, '#') + s + string(k - 1, '#');
    vector<string> w;
    for (size_t i = 0; i + k <= p.size(); ++i) w.push_back(p.substr(i, k));
    sort(w.begin(), w.end());
    return w;
}
int main(int argc, char** argv) {
    int kmin = atoi(argv[1]), kmax = atoi(argv[2]);
    u64 N = strtoull(argv[3], 0, 10);
    vector<bool> done(kmax + 1, false);
    int left = kmax - kmin + 1;
    for (u64 n = 2; n < N && left > 0; ++n) {
        int L = 63 - __builtin_clzll(n), pc = __builtin_popcountll(n);
        u64 x = n; int odd = 0, steps = 0;
        while (x != 1 && steps < 5000) {
            if (x & 1) { ++odd; x = (3 * x + 1) / 2; } else x /= 2;
            ++steps;
            if (odd && x != n && 63 - __builtin_clzll(x) == L && __builtin_popcountll(x) == pc) {
                string a = canon(n), b = canon(x);
                for (int k = kmin; k <= kmax; ++k) {
                    if (done[k]) continue;
                    if (spec(a, k) == spec(b, k)) {
                        printf("k=%d: n=%llu -> m=%llu (%d odd steps, %d steps)   %s  ~  %s\n",
                               k, n, x, odd, steps, a.c_str(), b.c_str());
                        fflush(stdout);
                        done[k] = true; --left;
                    } else break;  // spectra for larger k refine smaller k
                }
            }
        }
    }
    for (int k = kmin; k <= kmax; ++k)
        if (!done[k]) printf("k=%d: none below %llu\n", k, N);
}
