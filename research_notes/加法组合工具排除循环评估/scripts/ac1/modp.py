# Sumset view in Z/p: the set C(S,K) = {C(w) mod p} is a restricted K-fold sumset of
# {3^{K-1-i} 2^{s}}. Measure coverage and whether 0 is hit, for p | D=2^S-3^K.
from itertools import combinations
def factor(n):
    f = []; d = 2
    while d*d <= n:
        while n % d == 0: f.append(d); n //= d
        d += 1
    if n > 1: f.append(n)
    return f
for (S, K) in [(8, 5), (11, 6), (13, 8), (14, 8), (16, 10), (17, 10), (19, 12), (20, 12), (21, 13), (22, 13)]:
    D = 2**S - 3**K
    if D <= 0: continue
    ps = sorted(set(factor(D)))
    hits = {p: set() for p in ps}; zero_full = 0; N = 0
    for cuts in combinations(range(1, S), K-1):
        s = (0,) + cuts
        C = sum(3**(K-1-i) * 2**s[i] for i in range(K))
        N += 1
        if C % D == 0: zero_full += 1
        for p in ps: hits[p].add(C % p)
    cov = {p: (len(hits[p]), (0 in hits[p])) for p in ps}
    print(f"S={S} K={K} D={D} N_words={N} N/D={N/D:.3f} D|C count={zero_full} coverage per prime p:(#residues hit of p, 0 hit?) {cov}")
