"""Exact big-integer search: all primitive K-odd-step cycles of ax+1 and ax-1
(positive integers), K = 1..KMAX, for every odd a >= 3 with a < 2^ABITS.

Rigorous bound (product formula, c = +-1):
  c=+1: a = ceil(t)-1 is the only candidate, x_min <= 1/(t-a)
  c=-1: a = floor(t)+1 is the only candidate, x_min <= 1/(a-t)
with t = 2^{S/K}.  t is bracketed exactly by integer K-th roots.
usage: python -I cpm1_big.py KMAX ABITS
"""
import sys
from math import gcd

def iroot(n, k):
    """floor(n^(1/k)) exactly"""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x

def run_cycle(a, c, x, K, S):
    y, tot, el, gaps = x, 0, [], []
    for j in range(K):
        el.append(y)
        y = a * y + c
        if y <= 0:
            return None
        v = (y & -y).bit_length() - 1
        y >>= v
        tot += v
        gaps.append(v)
        if tot > S or y < x or (y == x and j < K - 1):
            return None
    if y == x and tot == S:
        return gaps, el
    return None

def search(KMAX, ABITS, P=96):
    out = []
    stats = {}
    for K in range(1, KMAX + 1):
        sims = 0
        maxB = 0
        for S in range(K, K * ABITS + 1):
            r = iroot(1 << (S + K * P), K)        # r <= t*2^P < r+1
            exact = (r ** K == 1 << (S + K * P))
            for c in (1, -1):
                if c == 1:
                    a = (r >> P) if not exact else (r >> P) - 1  # largest integer < t
                    if (r & ((1 << P) - 1)) == 0 and not exact:
                        a = (r >> P)  # t slightly above integer r/2^P
                    num = r - (a << P)               # >= (t-a)2^P - 1 ... lower bound of (t-a)*2^P is num
                    if num <= 0:
                        raise RuntimeError("precision")
                    B = (1 << P) // num               # x_min <= 1/(t-a) <= 2^P/num
                else:
                    a = (r >> P) + 1
                    num = (a << P) - r - 1           # (a-t)2^P > num
                    if exact:
                        num = (a << P) - r
                    if num <= 0:
                        raise RuntimeError("precision")
                    B = (1 << P) // num
                if a < 3 or a % 2 == 0 or a.bit_length() > ABITS:
                    continue
                maxB = max(maxB, B)
                for x in range(1, B + 1, 2):
                    sims += 1
                    res = run_cycle(a, c, x, K, S)
                    if res:
                        out.append((K, c, a, S, x, res[0], res[1]))
        stats[K] = (sims, maxB)
    return out, stats

if __name__ == "__main__":
    KMAX = int(sys.argv[1]); ABITS = int(sys.argv[2])
    out, stats = search(KMAX, ABITS)
    for K, (s, m) in stats.items():
        print(f"# K={K}: simulations={s}, max x-bound={m}")
    for K, c, a, S, x, g, el in out:
        if K == 1 and x == 1:
            continue  # trivial family a=2^S-c printed separately
        print(K, c, a, S, x, g, el)
    k1 = [(c, a) for K, c, a, S, x, g, el in out if K == 1]
    print("# K=1 cycles found:", len(k1), " all of form a=2^S-c, x=1:",
          all(a == (1 << S) - c for K, c, a, S, x, g, el in out if K == 1))
