"""Sum-product / AP statistics for cycle sets of ax+c, vs. orbit segments and random sets."""
import random, math
from fractions import Fraction

def step(x, a, c):
    y = a*x + c; u = 0
    while y % 2 == 0:
        y //= 2; u += 1
    return y, u

def find_cycles(a, c, xmax=20000, cap=2000, bound=10**30):
    cycles = {}
    for x0 in range(1, xmax, 2):
        if math.gcd(x0, c) != 1 and c not in (1, -1):
            pass
        seen = {}; x = x0; k = 0
        while x not in seen and k < cap and abs(x) < bound:
            seen[x] = k; x, _ = step(x, a, c); k += 1
        if x in seen:
            cyc = []; y = x
            while True:
                cyc.append(y); y, _ = step(y, a, c)
                if y == x: break
            key = min(cyc)
            if key > 0 and key not in cycles:
                cycles[key] = cyc
    return cycles

def stats(X):
    X = list(X); K = len(X)
    ss = len({x+y for i, x in enumerate(X) for y in X[i:]})
    pp = len({x*y for i, x in enumerate(X) for y in X[i:]})
    dd = len({x-y for x in X for y in X})
    # longest AP
    S = set(X); Xs = sorted(X); best = 1 if K else 0
    for i in range(K):
        for j in range(i+1, K):
            d = Xs[j]-Xs[i]; L = 2; z = Xs[j]+d
            while z in S: L += 1; z += d
            best = max(best, L)
    full = K*(K+1)//2
    return K, ss, pp, dd, full, best

def concurrent_lines(cyc, a, c):
    # pairs (x_j, x_{j+1}) lie on lines y = (a x + c)/2^u through (-c/a, 0)
    us = []
    for x in cyc:
        _, u = step(x, a, c); us.append(u)
    from collections import Counter
    cnt = Counter(us)
    # multiplicative energy lower bound of X vs X+c/a along the K pairs: sum n_u^2
    return len(cnt), max(cnt.values()), sum(v*v for v in cnt.values())

random.seed(1)
rows = []
targets = [(3, 1), (3, -1), (5, 1), (181, 1), (3, 13), (3, 5), (3, 7), (3, 11), (3, 17), (3, 19), (3, 23), (3, 25), (3, 29), (3, 31), (3, 37), (3, 41), (3, 43), (3, 47), (3, 101), (3, 211), (3, 341), (3, 427), (3, 499), (3, 997), (5, 9), (13, 9), (29, 9), (61, 9)]
print("map | K | |X+X| | |XX| | |X-X| | K(K+1)/2 | longestAP | #u-values | max line richness | sum n_u^2  | xmin")
allK = []
for a, c in targets:
    cy = find_cycles(a, c, xmax=4000 if a > 3 else 20000)
    for key in sorted(cy):
        X = cy[key]
        if len(X) < 2: continue
        K, ss, pp, dd, full, ap = stats(X)
        U, rich, e = concurrent_lines(X, a, c)
        allK.append((a, c, K, ss, pp, full, ap))
        print(f"{a}x{c:+d} | {K} | {ss} | {pp} | {dd} | {full} | {ap} | {U} | {rich} | {e} | {min(X)}")

# summary: fraction of cycles where |X+X| == K(K+1)/2 and |XX| == K(K+1)/2
n = len(allK)
print("cycles:", n, " Sidon(+):", sum(r[3] == r[5] for r in allK), " Sidon(x):", sum(r[4] == r[5] for r in allK), " maxAP:", max(r[6] for r in allK))

# comparison: Collatz orbit segments (not cycles) of 3x+1, length K, from random large starts
print("\nControl: 3x+1 orbit segments of length K (not cycles)")
for K in (5, 10, 20, 40, 70):
    agg = [0, 0, 0, 0]
    for t in range(50):
        x = random.randrange(10**12, 10**13) | 1; seg = []
        for _ in range(K):
            seg.append(x); x, _ = step(x, 3, 1)
        if len(set(seg)) < K: continue
        k, ss, pp, dd, full, ap = stats(seg)
        agg[0] += ss == full; agg[1] += pp == full; agg[2] = max(agg[2], ap); agg[3] += 1
    print(f"K={K}: trials={agg[3]} Sidon+ {agg[0]} Sidonx {agg[1]} maxAP {agg[2]}")

# rational cycle of 3x+1 for word with c(w)=13: identical stats as 3x+13 cycle (dilation)
print("\nDilation check: 3x+13 cycle containing 131 vs its rational 3x+1 cycle X/13")
cy = find_cycles(3, 13, xmax=200)
X = [cyc for k, cyc in cy.items() if k == 131][0]
Xq = [Fraction(x, 13) for x in X]
def stats_q(X):
    K = len(X)
    return K, len({x+y for i, x in enumerate(X) for y in X[i:]}), len({x*y for i, x in enumerate(X) for y in X[i:]})
print(stats_q(X), stats_q(Xq), "check 3*x+1 = 2^u x' for rationals:",
      all(any(3*Xq[i]+1 == Xq[(i+1) % len(Xq)]*2**u for u in range(1, 60)) for i in range(len(Xq))))
