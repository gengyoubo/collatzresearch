"""Cycle enumeration for T(n)=n/2 (even), (a n + bc)/2 (odd).  d = b*c (odd, signed)."""
from itertools import combinations
from math import gcd

def T(n, a, d):
    return n // 2 if n % 2 == 0 else (a * n + d) // 2

def cycle_from(x, a, d):
    cyc = [x]; y = T(x, a, d)
    while y != x:
        cyc.append(y); y = T(y, a, d)
        if len(cyc) > 100000: return None
    return cyc

def cycles_by_iteration(a, d, B, maxsteps=3000, bound=10**15):
    """all cycles reached from starts |n|<=B (both signs)."""
    found = {}
    for s in range(-B, B + 1):
        if s == 0: continue
        n = s; seen = {}
        for k in range(maxsteps):
            if abs(n) > bound: break
            if n in seen:
                c = cycle_from(n, a, d)
                key = min(c)
                found[key] = c
                break
            seen[n] = k; n = T(n, a, d)
    return list(found.values())

def cycles_by_vectors(a, Kmax, Smax):
    """parity vectors: returns list of (d, cycle) with d = 2^S - a^K (signed, odd), primitive (gcd divided)."""
    out = {}
    for K in range(1, Kmax + 1):
        for S in range(K, Smax + 1):
            D = 2**S - a**K
            if D == 0: continue
            # positions of odd steps among S steps; first step odd (rotation canonical-ish)
            for pos in combinations(range(1, S), K - 1):
                p = (0,) + pos
                # x0 * (2^S - a^K) = d * W ; W = sum a^{K-1-i} 2^{p_i}
                W = sum(a**(K - 1 - i) * 2**p[i] for i in range(K))
                g = gcd(W, abs(D))
                x = W // g; d = D // g
                if d % 2 == 0: continue
                c = cycle_from(x, a, d)
                if c is None or len(c) != S: continue
                out[(d, min(c))] = c
    return [(d, c) for (d, _), c in out.items()]
