"""Swap graph, S-unit / grammar complexity, and cross-prime correlation of c(w) mod D.

c(w) = sum_k 3^{R-k} 2^{j_k}  (j_1 < ... < j_R the positions of the 1s),  D = 2^S - 3^R.

Part A  swap graph on W_{S,R} (linear adjacent swaps 10 <-> 01)
  A1 exact law: moving a 1 from i to i+1 changes c by +3^b 2^i (b = #1s after it).
  A2 consequence: zeros of c mod any q | D, q coprime to 6, form an independent set.
  A3 BFS balls around the Christoffel rotations: residues covered mod D and first
     zero mod q, vs the random model.
Part B  S-unit length sigma(n) <= 3 test, and LZ (grammar proxy) growth for families.
Part C  cross-prime: N(q1 q2) * N / (N(q1) N(q2)) overall and per LZ tercile;
        divisor ladder N(d) / (N / d) for divisors d | D.
"""
import sys, random
from itertools import combinations
from collections import defaultdict, deque
from math import comb, gcd, exp
import numpy as np

random.seed(2)


def cval(w):
    c, b = 0, 0
    for i in range(len(w) - 1, -1, -1):
        if w[i]:
            c += 3 ** b * 2 ** i
            b += 1
    return c


def lz76(s):
    i, c, n = 0, 0, len(s)
    while i < n:
        l = 1
        while i + l <= n and s[i:i + l] in s[:i + l - 1]:
            l += 1
        c += 1
        i += l
    return c


def christoffel(S, R):
    return [(i + 1) * R // S - i * R // S for i in range(S)]


def factor(n):
    n, f, p = abs(n), {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def all_words(S, R):
    """numpy arrays: c values (int64) and the words as bit strings."""
    cs, ws = [], []
    for pos in combinations(range(S), R):
        c = 0
        for k, j in enumerate(pos):
            c += 3 ** (R - 1 - k) * 2 ** j
        cs.append(c)
        ws.append(pos)
    return np.array(cs, dtype=np.int64), ws


def word_str(pos, S):
    s = ['0'] * S
    for j in pos:
        s[j] = '1'
    return ''.join(s)


part = sys.argv[1] if len(sys.argv) > 1 else 'ABC'

# ================= Part A
if 'A' in part:
    print('A1 swap law check')
    ok = tot = 0
    for _ in range(2000):
        S = random.randint(3, 40)
        w = [random.randint(0, 1) for _ in range(S)]
        cand = [i for i in range(S - 1) if w[i] == 1 and w[i + 1] == 0]
        if not cand:
            continue
        i = random.choice(cand)
        b = sum(w[i + 1:])
        w2 = w[:]
        w2[i], w2[i + 1] = 0, 1
        tot += 1
        ok += cval(w2) - cval(w) == 3 ** b * 2 ** i
    print(f'  delta c = +3^b 2^i exact in {ok}/{tot}')

    print('A2/A3 BFS balls around Christoffel rotations')
    for S, R in [(21, 13), (22, 13), (20, 13), (22, 15)]:
        D = 2 ** S - 3 ** R
        M = abs(D)
        cs, ws = all_words(S, R)
        idx = {p: n for n, p in enumerate(ws)}
        N = len(ws)
        ch = christoffel(S, R)
        srcs = set()
        for r in range(S):
            rot = ch[r:] + ch[:r]
            srcs.add(tuple(i for i in range(S) if rot[i]))
        dist = [-1] * N
        dq = deque()
        for p in srcs:
            dist[idx[p]] = 0
            dq.append(idx[p])
        while dq:
            u = dq.popleft()
            pos = ws[u]
            st = set(pos)
            for k, j in enumerate(pos):
                for nj in (j - 1, j + 1):
                    if 0 <= nj < S and nj not in st:
                        np_ = tuple(sorted(pos[:k] + (nj,) + pos[k + 1:]))
                        v = idx[np_]
                        if dist[v] < 0:
                            dist[v] = dist[u] + 1
                            dq.append(v)
        dist = np.array(dist)
        qs = [q for q in factor(D) if 6 < q < N // 20]
        print(f'  S={S} R={R} D={D} N={N} maxdist={dist.max()} primes used={qs}')
        # independence check: no swap edge joins two zeros mod q
        for q in qs:
            z = (cs % q == 0)
            bad = 0
            for u in np.nonzero(z)[0][:3000]:
                pos = ws[u]; st = set(pos)
                for k, j in enumerate(pos):
                    for nj in (j - 1, j + 1):
                        if 0 <= nj < S and nj not in st:
                            if z[idx[tuple(sorted(pos[:k] + (nj,) + pos[k + 1:]))]]:
                                bad += 1
            print(f'    q={q}: zeros={z.sum()} (exp {N / q:.0f}); zero-zero swap edges={bad}')
        cum = 0
        line = []
        for d in range(0, dist.max() + 1, max(1, dist.max() // 8)):
            ball = dist <= d
            B = ball.sum()
            cov = len(set((cs[ball] % M).tolist()))
            rnd = M * (1 - exp(-B / M))
            fz = {q: int((cs[ball] % q == 0).sum()) for q in qs}
            line.append(f'd={d}: |B|={B} cov/rand={cov / rnd:.3f} zeros_q={fz}')
        print('    ' + '\n    '.join(line))

# ================= Part B
if 'B' in part:
    print('\nB1 S-unit length sigma(c(w)) <= 3 (signed units 2^a 3^b)')
    for S, R in [(14, 9), (16, 10)]:
        cs, ws = all_words(S, R)
        B = int(cs.max()) * 4
        units = set()
        a = 1
        while a <= B:
            b = a
            while b <= B:
                units.add(b); units.add(-b)
                b *= 3
            a *= 2
        units = sorted(units)
        L1 = set(units)
        L2 = set(x + y for x in units for y in units if abs(x + y) <= 2 * B)
        hist = defaultdict(lambda: defaultdict(int))
        for c, pos in zip(cs.tolist(), ws):
            if c in L1:
                s = 1
            elif c in L2:
                s = 2
            elif any((c - u) in L2 for u in units):
                s = 3
            else:
                s = 4
            lz = lz76(word_str(pos, S))
            hist[lz][s] += 1
        print(f'  S={S} R={R}: rows LZ, cols sigma=1,2,3,>=4')
        for lz in sorted(hist):
            h = hist[lz]
            print(f'    LZ={lz}: ' + ' '.join(f'{h[s]}' for s in (1, 2, 3, 4)))

    print('\nB2 LZ growth by family')
    def block(S, R): return [1] * R + [0] * (S - R)
    def mruns(S, R, m):
        w = [0] * S; per = S // m; ones = R // m
        for t in range(m):
            for u in range(ones):
                w[t * per + u] = 1
        extra = R - sum(w); i = 0
        while extra:
            if w[i] == 0: w[i] = 1; extra -= 1
            i += 1
        return w
    def kswap(S, R, k):
        w = christoffel(S, R)
        for _ in range(k):
            c = [i for i in range(S - 1) if w[i] != w[i + 1]]
            i = random.choice(c); w[i], w[i + 1] = w[i + 1], w[i]
        return w
    def rnd(S, R):
        w = [1] * R + [0] * (S - R); random.shuffle(w); return w
    for S in [64, 128, 256, 512, 1024]:
        R = round(S / 1.585)
        while gcd(S, R) != 1: R += 1
        fam = {'Christoffel': christoffel(S, R), 'block': block(S, R), '4-runs': mruns(S, R, 4),
               '6-swap': kswap(S, R, 6), 'random': rnd(S, R)}
        print(f'  S={S}: ' + ' '.join(f'{k}={lz76("".join(map(str, v)))}' for k, v in fam.items()))

# ================= Part C
if 'C' in part:
    print('\nC cross-prime correlation and divisor ladder')
    for S in range(18, 23):
        for R in range(int(S / 1.585) - 1, int(S / 1.585) + 3):
            D = 2 ** S - 3 ** R
            N = comb(S, R)
            f = factor(D)
            divs = [1]
            for p, e in f.items():
                divs = [d * p ** k for d in divs for k in range(e + 1)]
            divs = sorted(d for d in divs if 1 < d <= N // 10 and gcd(d, 6) == 1)
            if len([p for p in f if p in divs]) < 2:
                continue
            cs, ws = all_words(S, R)
            lzs = np.array([lz76(word_str(p, S)) for p in ws])
            t1, t2 = np.quantile(lzs, [1 / 3, 2 / 3])
            bins = {'low': lzs <= t1, 'mid': (lzs > t1) & (lzs <= t2), 'high': lzs > t2}
            print(f'  S={S} R={R} D={D}={dict(f)} N={N}')
            ladder = []
            for d in divs:
                Nd = int((cs % d == 0).sum())
                ladder.append(f'{d}:{Nd / (N / d):.2f}')
            print('    ladder N(d)/(N/d): ' + ' '.join(ladder))
            ps = [p for p in f if p in divs]
            for i in range(len(ps)):
                for j in range(i + 1, len(ps)):
                    q1, q2 = ps[i], ps[j]
                    if q1 * q2 not in divs:
                        continue
                    row = []
                    for name, m in [('all', np.ones(N, bool))] + list(bins.items()):
                        sub = cs[m]; n = len(sub)
                        a = (sub % q1 == 0); b = (sub % q2 == 0)
                        na, nb, nab = a.sum(), b.sum(), (a & b).sum()
                        r = nab * n / (na * nb) if na and nb else float('nan')
                        row.append(f'{name}: {r:.2f} (n_ab={nab}, exp {na * nb / n:.1f})')
                    print(f'    q1={q1} q2={q2}  joint/product  ' + ' | '.join(row))
