"""ε* for the unrestricted class (one-hot of x, i.e. L_k with 2^k > 1.5N+1) equals 2/ℓ_max,
ℓ_max = longest path x0 -> ... in the truncated graph {x -> T x : x <= N} (edges out of x in {1,2} excluded)."""
import sys
from functools import lru_cache
import sys; sys.setrecursionlimit(100000)
a, b = 3, 1
for N in [1024, 8192, 65536, 2**20]:
    memo = {}
    def ell(x):
        # number of edges from x until leaving [1,N] or hitting {1,2}
        path = []
        while x <= N and x not in (1, 2) and x not in memo:
            path.append(x); x = x // 2 if x % 2 == 0 else (a * x + b) // 2
        base = memo.get(x, 0)
        for i, z in enumerate(reversed(path)):
            memo[z] = base + i + 1
        return memo.get(path[0], base) if path else base
    L = max(ell(x) for x in range(1, N + 1))
    print(f"N={N} ell_max={L} 2/ell_max={2/L:.4e}")
