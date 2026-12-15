"""G9.3（整除 ⇒ 复杂度受限）的数值侧面。

复杂度（同 G9-inner）：同斜率 R/S 的机械词就是 Christoffel 循环词 C 的旋转。
  p(w) = 把整圈切成 C 的因子所需的最少段数；d(w) = 与 C 的某个旋转的最小汉明距离。
A. 3x+q 循环（每个串都是 3x+f(w) 的循环）：p/sqrt(R)、d/sqrt(R) 与同 (S,R) 随机串比较。
B. 分级：全部本原串上，约化分母 f(w) = D/gcd(c,D) 与 d、p 的秩相关；f 最小 1% 的串的平均复杂度。
C. 已知方向（复杂度下界）：循环点都 < 2^k 时，长 k 的循环因子两两不同；3x+q 循环上核对。
运行：python -B g9_3_check.py
"""
import math
import random
from itertools import combinations

import numpy as np

from g3_negation_check import cycles_3xq


def christoffel(S, R):
    return [((t + 1) * R) // S - (t * R) // S for t in range(S)]


def complexity(w):
    S, R = len(w), sum(w)
    C = christoffel(S, R)
    # d
    d = min(sum(w[t] != C[(t + k) % S] for t in range(S)) for k in range(S))
    # p：L(a) = 从 a 起与 C 某旋转的最长公共前缀（上限 S）
    L = []
    for a in range(S):
        best = 0
        for k in range(S):
            l = 0
            while l < S and w[(a + l) % S] == C[(k + l) % S]:
                l += 1
            best = max(best, l)
            if best == S:
                break
        L.append(best)
    p = S
    for a in range(S):
        pos, cnt = 0, 0
        while pos < S:
            pos += L[(a + pos) % S]
            cnt += 1
        p = min(p, cnt)
    return p, d


def rand_word(rng, S, R):
    pos = set(rng.sample(range(S), R))
    return [1 if t in pos else 0 for t in range(S)]


def primitive(w):
    S = len(w)
    return all(w[k:] + w[:k] != w for k in range(1, S) if S % k == 0)


def partA():
    rng = random.Random(41)
    rows = []
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            S = len(cyc)
            if S < 6 or S > 80:
                continue
            w = [v & 1 for v in cyc]
            R = sum(w)
            if math.gcd(S, R) != 1:
                continue
            p, d = complexity(w)
            rp, rd = [], []
            for _ in range(30):
                pp, dd = complexity(rand_word(rng, S, R))
                rp.append(pp)
                rd.append(dd)
            rows.append((q, S, R, p, d, np.mean(rp), np.mean(rd)))
    return rows


def ranks(x):
    x = np.asarray(x, float)
    order = np.argsort(x, kind="mergesort")
    r = np.empty(len(x))
    r[order] = np.arange(len(x))
    # 平均并列
    _, inv, cnt = np.unique(x, return_inverse=True, return_counts=True)
    sums = np.bincount(inv, weights=r)
    return (sums / cnt)[inv]


def spearman(a, b):
    ra, rb = ranks(a), ranks(b)
    return float(np.corrcoef(ra, rb)[0, 1])


def partB():
    out = []
    for S, R in ((13, 8), (15, 9), (16, 10), (17, 10), (18, 11)):
        D = 2 ** S - 3 ** R
        logf, ds, ps = [], [], []
        for pos in combinations(range(S), R):
            if pos[0] != 0:
                continue  # 每个循环类至少有一个以 1 开头的旋转；按旋转去重见下
            w = [0] * S
            for t in pos:
                w[t] = 1
            # 只保留字典序最大旋转作代表（以 1 开头）
            if any(w[k:] + w[:k] > w for k in range(1, S)):
                continue
            if not primitive(w):
                continue
            c, j = 0, 0
            for t in range(S):
                if w[t]:
                    c += 2 ** t * 3 ** (R - 1 - j)
                    j += 1
            f = D // math.gcd(c, D)
            p, d = complexity(w)
            logf.append(math.log(f))
            ds.append(d)
            ps.append(p)
        logf, ds, ps = map(np.array, (logf, ds, ps))
        k = max(1, len(logf) // 100)
        low = np.argsort(logf)[:k]
        out.append((S, R, D, len(logf), spearman(logf, ds), spearman(logf, ps),
                    ds[low].mean(), ds.mean(), ps[low].mean(), ps.mean(), int(np.exp(logf.min()) + 0.5)))
    return out


def partC():
    bad = tot = 0
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            S = len(cyc)
            if S < 2:
                continue
            w = [v & 1 for v in cyc]
            k = max(cyc).bit_length()
            facs = {tuple(w[(t + i) % S] for i in range(k)) for t in range(S)}
            tot += 1
            bad += len(facs) != S
    return tot, bad


def main():
    rows = partA()
    rp = np.array([r[3] / math.sqrt(r[2]) for r in rows])
    rd = np.array([r[4] / math.sqrt(r[2]) for r in rows])
    qp = np.array([r[3] / r[5] for r in rows])
    qd = np.array([r[4] / max(r[6], 1e-9) for r in rows])
    big = [r for r in rows if r[2] >= 16]
    print(f"A. 3x+q 循环 {len(rows)} 个（gcd(S,R)=1，6 <= S <= 80）：")
    print(f"   p/sqrt(R) 中位数 {np.median(rp):.2f}，最大 {rp.max():.2f}；d/sqrt(R) 中位数 {np.median(rd):.2f}，最大 {rd.max():.2f}")
    print(f"   与同 (S,R) 随机串之比：p 中位数 {np.median(qp):.2f}，d 中位数 {np.median(qd):.2f}")
    print(f"   R >= 16 的 {len(big)} 个中，p >= 2 sqrt(R) 的 {sum(r[3] >= 2 * math.sqrt(r[2]) for r in big)} 个，"
          f"d >= 2 sqrt(R) 的 {sum(r[4] >= 2 * math.sqrt(r[2]) for r in big)} 个")
    top = sorted(rows, key=lambda r: -r[3] / math.sqrt(r[2]))[:3]
    print("   复杂度最高的三个：" + "；".join(f"q={q} S={S} R={R} p={p} d={d}" for q, S, R, p, d, _, _ in top))
    print("B. 全部本原串（按旋转去重）：秩相关 ρ(log f, d)、ρ(log f, p)；f 最小 1% 的平均 d、p 对比全体")
    for S, R, D, n, sd, sp, dl, da, pl, pa, fmin in partB():
        print(f"   S={S} R={R} D={D} 串 {n}：ρ_d={sd:+.3f} ρ_p={sp:+.3f}；d {dl:.2f} vs {da:.2f}，p {pl:.2f} vs {pa:.2f}；最小 f = {fmin}")
    tot, bad = partC()
    print(f"C. 3x+q 循环 {tot} 个：k = bit_length(X) 时长 k 循环因子两两不同 {'全部成立' if bad == 0 else f'失败 {bad}'}")


if __name__ == "__main__":
    main()
