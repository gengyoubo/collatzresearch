"""Vandermonde 乘积联合（G9-commutator.md 第 11 节）。

V = prod_{t<u} (n_t - n_u)，k = S 个循环点。
下界（积公式 + Bhargava）：|V| >= 2^{sum l} 3^{sum v} prod_{p>=5} p^{v_p(sf(k))}，sf(k) = prod_{j<k} j!。
上界（Fekete）：k 个点落在长 L 的区间，|V| <= (L/2)^{C(k,2)} M_k，M_k 为 [-1,1] 上的最大值（Gauss-Lobatto 点）。
得跨度下界 L_V；与单对界 max 2^l 3^v、分组计数界 max_l 2^l (最大同余类 - 1) 比较。
1. 3x+q 循环：v_2(V) = sum l 恰好成立；L_V <= X - m；三种界的比较。
2. 只看串（S 到 400）：随机串、机械串的 L_V 增长指数。
3. 轨道不变的矩恒等式：sum_偶 n = sum_奇 n + qR；3 sum_偶 n^2 = 5 sum_奇 n^2 + 6q sum_奇 n + q^2 R。
运行：python -B g9_vandermonde_check.py
"""
import math
import random

import numpy as np
from numpy.polynomial import legendre as Lg

from g3_negation_check import cycles_3xq
from g9_energy_check import coincid, mech


def log_Mk(k):
    """[-1,1] 上 k 点 Vandermonde 最大值的自然对数（Fekete = Gauss-Lobatto 点）。"""
    if k <= 1:
        return 0.0
    if k == 2:
        return math.log(2)
    der = Lg.legder([0] * (k - 1) + [1])
    pts = np.concatenate(([-1.0], np.sort(Lg.legroots(der).real), [1.0]))
    s = 0.0
    for i in range(k):
        for j in range(i + 1, k):
            s += math.log(pts[j] - pts[i])
    return s


def log_sf_extra(k):
    """sum_{p>=5} v_p(sf(k)) log p，sf(k) = prod_{j<k} j!。"""
    s = 0.0
    for j in range(2, k):
        x = j
        for p in (2, 3):
            while x % p == 0:
                x //= p
        if x > 1:
            s += (k - j) * math.log(x)  # 因子 j 在 sf(k) 中出现 k - j 次
    return s


def bounds(w):
    S = len(w)
    sl = sv = 0
    best_pair = 1
    for t in range(S):
        for u in range(t + 1, S):
            l, v = coincid(w, t, u)
            sl += l
            sv += v
            best_pair = max(best_pair, 2 ** l * 3 ** v)
    k = S
    pairs = k * (k - 1) // 2
    logV_low = sl * math.log(2) + sv * math.log(3) + log_sf_extra(k)
    LV = 2 * math.exp((logV_low - log_Mk(k)) / pairs)
    # 分组计数：同余类 mod 2^l 的大小
    grp = 1
    for l in range(1, S):
        cnt = {}
        for t in range(S):
            key = tuple(w[(t + i) % S] for i in range(l))
            cnt[key] = cnt.get(key, 0) + 1
        mx = max(cnt.values())
        if mx <= 1:
            break
        grp = max(grp, 2 ** l * (mx - 1))
    return sl, sv, LV, best_pair, grp


def part1():
    rows = []
    bad = 0
    mom_bad = 0
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            S = len(cyc)
            if S < 3 or S > 90:
                continue
            w = [v & 1 for v in cyc]
            R = sum(w)
            V = 1
            for t in range(S):
                for u in range(t + 1, S):
                    V *= cyc[t] - cyc[u]
            sl, sv, LV, bp, grp = bounds(w)
            v2 = 0
            while V % 2 == 0:
                V //= 2
                v2 += 1
            span = max(cyc) - min(cyc)
            if v2 != sl or LV > span * (1 + 1e-9):
                bad += 1
            O1 = sum(n for n in cyc if n & 1)
            E1 = sum(n for n in cyc if not n & 1)
            O2 = sum(n * n for n in cyc if n & 1)
            E2 = sum(n * n for n in cyc if not n & 1)
            if E1 != O1 + q * R or 3 * E2 != 5 * O2 + 6 * q * O1 + q * q * R:
                mom_bad += 1
            rows.append((LV / span, LV / bp, LV / grp))
    return rows, bad, mom_bad


def part2():
    rng = random.Random(21)
    out = []
    for S in (50, 100, 200, 400):
        R = int(S / math.log2(3))
        pos = set(rng.sample(range(S), R))
        wr = [1 if t in pos else 0 for t in range(S)]
        wm = mech(S, R, 0.3)
        res = []
        for w in (wr, wm):
            sl, sv, LV, bp, grp = bounds(w)
            pairs = S * (S - 1) // 2
            res.append((sl / pairs, LV, grp))
        out.append((S, R, res))
    return out


def main():
    rows, bad, mom_bad = part1()
    print(f"1. 3x+q 循环 {len(rows)} 个：v_2(V) = sum l 且 L_V <= X - m "
          f"{'全部成立' if bad == 0 else f'失败 {bad}'}；矩恒等式{'全部成立' if mom_bad == 0 else f'失败 {mom_bad}'}")
    for name, i in (("L_V / 实际跨度", 0), ("L_V / 单对界", 1), ("L_V / 分组计数界", 2)):
        xs = sorted(r[i] for r in rows)
        print(f"   {name}：中位数 {xs[len(xs) // 2]:.3f}，最大 {xs[-1]:.3f}")
    print("2. 只看串：平均公共前缀 / Vandermonde 跨度界 L_V / 分组计数界")
    for S, R, res in part2():
        (ar, lr, gr), (am, lm, gm) = res
        print(f"   S={S:3d}：随机串 {ar:.2f} / {lr:9.1f} / {gr:6d}　　机械串 {am:.2f} / {lm:9.1f} / {gm:6d}"
              f"　（log L_V / log S：{math.log(lr) / math.log(S):.2f}，{math.log(lm) / math.log(S):.2f}）")


if __name__ == "__main__":
    main()
