"""相对化检验的数据：3x+q 循环按 gcd(S,R) 分类、g=2 分解恒等式、
前缀 lcm 的 K 与 V 的光滑部分、逐素数同余的命中数。运行 python -B g2_relativize.py。"""
import math, random, statistics, itertools
from collections import defaultdict
import numpy as np
from g2_prefix_lcm import audit


def all_words(S, R):
    """长 S、重 R 的全部串的余项 c 与位掩码（第 p 位为 1 表示第 p 步是奇步）。"""
    p3 = [3**k for k in range(R + 1)]
    arrs = {0: (np.zeros(1, np.int64), np.zeros(1, np.int64))}
    for p in range(S):
        new = {}
        for j in range(max(0, R - (S - p - 1)), min(p + 1, R) + 1):
            cs, ms = [], []
            if j in arrs:
                cs.append(arrs[j][0]); ms.append(arrs[j][1])
            if j - 1 in arrs:
                cs.append(arrs[j-1][0] + np.int64(2**p * p3[R - j]))
                ms.append(arrs[j-1][1] | np.int64(1 << p))
            if cs:
                new[j] = (np.concatenate(cs), np.concatenate(ms))
        arrs = new
    return arrs[R]


def cval(w):
    R = sum(w)
    return sum(2**p * 3**(R-1-j) for j, p in enumerate(i for i, b in enumerate(w) if b))


def primitive(w):
    return all(w != w[k:] + w[:k] for k in range(1, len(w)) if len(w) % k == 0)


def canon(w):
    return min(w[k:] + w[:k] for k in range(len(w)))


def mobius(n):
    r, k = 1, 2
    while k * k <= n:
        if n % k == 0:
            n //= k
            if n % k == 0: return 0
            r = -r
        k += 1
    return -r if n > 1 else r


def necklaces(S, R):
    g = math.gcd(S, R)
    return sum(mobius(d) * math.comb(S // d, R // d) for d in range(1, g + 1) if g % d == 0) // S


def run_cycle(w, q):
    """串 w 作为 3x+q 整数循环的全部点；检验闭合与奇偶。"""
    S, R = len(w), sum(w)
    c, D = cval(w), 2**S - 3**R
    G = math.gcd(c, D); assert D // G == q
    x, xs = c // G, []
    for b in w:
        assert x % 2 == b and x % 3 and math.gcd(x, q) == 1
        xs.append(x); x = (3*x + q) // 2 if b else x // 2
    assert x == xs[0]
    return xs


def part1(SMAX=24, QMAX=100):
    """S<=SMAX 的全部本原串：每个串恰为 3x+q(w) 的循环，q(w)=D/gcd(c,D)。"""
    cycles, pairs = {}, []
    for S in range(2, SMAX + 1):
        for R in range(1, S):
            D = 2**S - 3**R
            if D <= 0: break
            cs, ms = all_words(S, R)
            q = D // np.gcd(cs, np.int64(D))
            qmin = None
            for idx in np.argsort(q, kind="stable"):
                qi = int(q[idx])
                if qmin is not None and qi > QMAX: break
                w = tuple((int(ms[idx]) >> i) & 1 for i in range(S))
                if not primitive(w): continue
                if qmin is None: qmin = qi
                if qi > QMAX: break
                cycles[(qi, canon(w))] = (S, R)
            pairs.append((S, R, math.gcd(S, R), D, necklaces(S, R), qmin))
    print(f"[1] S<={SMAX}：{len(pairs)} 组 (S,R)，q<={QMAX} 的本原循环 {len(cycles)} 个")
    byq = defaultdict(list)
    for (q, w), (S, R) in cycles.items():
        byq[q].append((S, R, w))
    n1 = ng = 0
    for q in sorted(byq):
        for S, R, w in sorted(byq[q]):
            xs = run_cycle(w, q)
            if math.gcd(S, R) > 1:
                ng += 1
                if ng <= 6:
                    odd = sorted(x for x, b in zip(xs, w) if b)
                    print(f"    3x+{q:<3} (S,R)=({S},{R}) g={math.gcd(S, R)}  奇数元 {odd[:6]}{' ...' if len(odd) > 6 else ''}")
            else:
                n1 += 1
    print(f"    q<={QMAX}：g=1 {n1} 个，g>1 {ng} 个；"
          f"参数对中 g>1 占 {sum(p[2] > 1 for p in pairs)}/{len(pairs)}")
    for lab, sel in (("g=1", lambda g: g == 1), ("g>1", lambda g: g > 1)):
        rat = sorted(q * N / D for S, R, g, D, N, q in pairs if sel(g) and q and S >= 8)
        print(f"    q_min/(D/N), S>=8, {lab}: {len(rat)} 对  最小 {rat[0]:.3f}  10% {rat[len(rat)//10]:.3f}  中位 {statistics.median(rat):.3f}")
    return cycles


def part2(SMAX=20):
    """g=2：平衡切分存在，且 G = gcd(2^s-3^r, e0+e1)·gcd(2^s+3^r, e0-e1)。"""
    n = 0
    for S in range(4, SMAX + 1, 2):
        s = S // 2
        for R in range(2, S, 2):
            D = 2**S - 3**R
            if D <= 0: break
            if math.gcd(S, R) != 2: continue
            r = R // 2; P, Q = 3**r, 2**s
            assert D == (Q - P) * (Q + P) and math.gcd(Q - P, Q + P) == 1
            for pos in itertools.combinations(range(S), R):
                ps = set(pos); w = tuple(int(t in ps) for t in range(S))
                if not primitive(w): continue
                k = next(k for k in range(S) if sum((w[k:] + w[:k])[:s]) == r)
                v = w[k:] + w[:k]; e0, e1 = cval(v[:s]), cval(v[s:])
                assert cval(v) == P * e0 + Q * e1
                assert math.gcd(cval(w), D) == math.gcd(Q - P, e0 + e1) * math.gcd(Q + P, e0 - e1)
                n += 1
    print(f"[2] g=2 分解恒等式：S<={SMAX} 的 {n} 个本原串全部成立")


def part3(cycles):
    """G8-integer 式 (3) 在 g>1 的 3x+q 循环上也成立（相对化）。"""
    n = 0
    for (q, w), (S, R) in cycles.items():
        g = math.gcd(S, R)
        if g == 1: continue
        s, r = S // g, R // g
        xs = run_cycle(w, q)
        assert all(max(xs[i::s]) >= 3**r / (2**s - 3**r) for i in range(s))
        n += 1
    print(f"[3] G8-integer 式 (3)：在 {n} 个 g>1 的 3x+q 循环上全部成立")


def smooth_part(n, y):
    k = 1
    for p in range(2, y + 1):
        if all(p % d for d in range(2, int(p**.5) + 1)):
            while n % p == 0: n //= p; k *= p
    return k


def part4(samples=1500):
    """前缀 lcm 的 K 与 V=B/G 的光滑部分。"""
    random.seed(1)
    print("[4]  S   R  串数  log2K中位  S-光滑中位  K=S-光滑  K|S^2-光滑  K=1")
    for S, R in ((18, 11), (20, 12), (22, 13), (24, 15), (26, 16)):
        rows = []
        for _ in range(samples):
            rest = ['1'] * (R - 2) + ['0'] * (S - R - 1); random.shuffle(rest)
            B, D, G, K, _, _ = audit('110' + ''.join(rest))
            if B <= 0: continue
            V = B // G; s1, s2 = smooth_part(V, S), smooth_part(V, S * S)
            assert V % K == 0
            rows.append((math.log2(K), math.log2(s1), K == s1, s2 % K == 0, K == 1))
        m = len(rows)
        print(f"    {S:2d} {R:3d} {m:5d}  {statistics.median(t[0] for t in rows):7.2f}  {statistics.median(t[1] for t in rows):9.2f}"
              f"  {sum(t[2] for t in rows)/m:8.2f}  {sum(t[3] for t in rows)/m:8.2f}  {sum(t[4] for t in rows)/m:5.2f}")


def factor(n):
    f, p = [], 2
    while p * p <= n:
        while n % p == 0: f.append(p); n //= p
        p += 1
    if n > 1: f.append(n)
    return f


def part5():
    """逐素数同余：每个 p^e || D 整除 c 的串数，与 串数/p^e 比较。"""
    print("[5] (S,R)  D  各素数幂 实际/期望  D|c 的串数  串数/D")
    for S, R in ((24, 15), (27, 17), (29, 18)):
        D = 2**S - 3**R; cs, _ = all_words(S, R); n = len(cs); f = factor(D)
        parts = []
        for p in sorted(set(f)):
            pe = p ** f.count(p)
            parts.append(f"{pe}:{int(np.count_nonzero(cs % pe == 0))}/{n/pe:.1f}")
        full = int(np.count_nonzero(cs % D == 0))
        assert full == 0
        print(f"    ({S},{R})  {'·'.join(map(str, f))}  {'  '.join(parts)}  {full}  {n/D:.3f}")


if __name__ == '__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    cyc = part1()
    part2()
    part3(cyc)
    part4()
    part5()
