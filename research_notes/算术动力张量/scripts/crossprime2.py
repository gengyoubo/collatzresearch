"""Follow-up to Part C of swap_sunit_corr.py.
(1) gcd(S,R)=2, S=2S', R=2R': D = D' * E with E = 2^S' + 3^R'.  Mod E, 3^R' = -2^S', so for
    w = u v with u, v in W_{S',R'}:  c(uv) = 3^{R'} c(u) + 2^{S'} c(v) = 2^{S'} (c(v) - c(u))  (mod E).
    Hence E | c(uv)  <=>  c(u) = c(v) mod E.  Predicted N(E) = #{balanced splits colliding mod E} + rest/E.
(2) gcd(S,R)=1 cases: joint/product ratios for prime pairs, with Poisson z-scores, per LZ tercile.
"""
import numpy as np
from itertools import combinations
from math import comb, gcd, sqrt
from collections import Counter
exec(open('swap_sunit_corr.py', encoding='utf-8').read().split("part = sys.argv")[0])

print('(1) half-collision law for gcd(S,R)=2')
for S, R in [(22, 14), (20, 12), (20, 14), (18, 10), (22, 12)]:
    Sp, Rp = S // 2, R // 2
    E = 2 ** Sp + 3 ** Rp
    D = 2 ** S - 3 ** R
    cs, ws = all_words(S, R)
    obs = int((cs % E == 0).sum())
    # balanced splits
    cu = Counter()
    for pos in combinations(range(Sp), Rp):
        cu[sum(3 ** (Rp - 1 - k) * 2 ** j for k, j in enumerate(pos)) % E] += 1
    coll = sum(v * v for v in cu.values())
    nbal = comb(Sp, Rp) ** 2
    pred = coll + (len(cs) - nbal) / E
    # law check on balanced words
    bad = 0
    for pos in list(combinations(range(S), R))[:20000]:
        u = [j for j in pos if j < Sp]
        if len(u) != Rp:
            continue
        v = [j - Sp for j in pos if j >= Sp]
        c = sum(3 ** (R - 1 - k) * 2 ** j for k, j in enumerate(pos))
        cuv = sum(3 ** (Rp - 1 - k) * 2 ** j for k, j in enumerate(u))
        cvv = sum(3 ** (Rp - 1 - k) * 2 ** j for k, j in enumerate(v))
        bad += (c - 2 ** Sp * (cvv - cuv)) % E != 0
    print(f'  S={S} R={R} E={E}={factor(E)}: N(E) observed={obs}, predicted={pred:.1f} '
          f'(collisions incl. squares {coll}, squares {comb(Sp, Rp)}); random N/E={len(cs) / E:.1f}; law violations={bad}')

print('\n(2) gcd(S,R)=1 cases')
done = 0
for S in range(17, 24):
    for R in range(int(S / 1.585) - 2, int(S / 1.585) + 4):
        if gcd(S, R) != 1 or R >= S:
            continue
        D = 2 ** S - 3 ** R
        N = comb(S, R)
        if N > 900000:
            continue
        f = factor(D)
        ps = sorted(p for p in f if p > 3)
        pairs = [(a, b) for i, a in enumerate(ps) for b in ps[i + 1:] if a * b <= N / 30]
        sq = [p for p in ps if f[p] >= 2 and p * p <= N / 30]
        if not pairs and not sq:
            continue
        cs, ws = all_words(S, R)
        lzs = np.array([lz76(word_str(p, S)) for p in ws])
        t1, t2 = np.quantile(lzs, [1 / 3, 2 / 3])
        bins = [('all', np.ones(N, bool)), ('low', lzs <= t1), ('mid', (lzs > t1) & (lzs <= t2)), ('high', lzs > t2)]
        print(f'  S={S} R={R} D={D}={f} N={N}')
        for q1, q2 in pairs:
            row = []
            for name, m in bins:
                sub = cs[m]; n = len(sub)
                if n == 0:
                    continue
                a = sub % q1 == 0; b = sub % q2 == 0
                e = a.sum() * b.sum() / n; o = (a & b).sum()
                row.append(f'{name}: {o}/{e:.1f} z={(o - e) / sqrt(e) if e else 0:+.1f}')
            print(f'    ({q1},{q2}) obs/exp  ' + ' | '.join(row))
        for p in sq:
            a = cs % p == 0; b = cs % (p * p) == 0
            e = a.sum() / p
            print(f'    p^2={p}^2: N(p^2)={b.sum()} vs N(p)/p={e:.1f} z={(b.sum() - e) / sqrt(e):+.1f}')
        done += 1
print('cases', done)
