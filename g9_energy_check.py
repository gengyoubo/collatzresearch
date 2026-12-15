"""总外积能量与柯西-施瓦茨（G9-commutator.md 第 7 节），精确整数 / 分数。

E = sum_{i<j} (c_i D_j - c_j D_i)^2 = |c|^2 |D|^2 - <c,D>^2（Lagrange 恒等式）
  = |D|^2 * min_t |c - t D|^2 = (sum D_i^2) * sum D_i^2 (xi_i - xibar)^2，xi = c/D。
1. 随机块族上核对三种形式。
2. 连续分块：循环（3x+q）的任意 p >= 2 分块都有 E > 0（有理循环同样成立）。
3. 2 进加权能量：|n_t - n_u| >= 2^l 3^v（共享前缀长 l、共享过去含 v 个 1），
   故 S^2 (X - m)^2 / 4 >= Q(w) = sum_{t<u} 4^l 9^v（Popoviciu）。
   比较 L2 界 2 sqrt(Q)/S 与单对 L∞ 界 max 2^l 3^v。
运行：python -B g9_energy_check.py
"""
import math
import random
from fractions import Fraction

from g3_negation_check import cycles_3xq
from g9_commutator_check import block


def energy_forms(cs, Ds):
    E1 = sum((cs[i] * Ds[j] - cs[j] * Ds[i]) ** 2 for i in range(len(cs)) for j in range(i + 1, len(cs)))
    nc, nD, ip = sum(c * c for c in cs), sum(d * d for d in Ds), sum(c * d for c, d in zip(cs, Ds))
    E2 = nc * nD - ip * ip
    t = Fraction(ip, nD)
    E3 = nD * sum((c - t * d) ** 2 for c, d in zip(cs, Ds))
    ok = E1 == E2 == E3
    if all(Ds):
        xib = Fraction(ip, nD)
        E4 = nD * sum(d * d * (Fraction(c, d) - xib) ** 2 for c, d in zip(cs, Ds))
        ok = ok and E4 == E1
    return ok, E1


def part1(trials=3000):
    rng = random.Random(5)
    bad = 0
    for _ in range(trials):
        p = rng.randint(2, 7)
        blocks = [[rng.randint(0, 1) for _ in range(rng.randint(1, 12))] for _ in range(p)]
        cs, Ds = [], []
        for b in blocks:
            c, l, r = block(b)
            cs.append(c)
            Ds.append(2 ** l - 3 ** r)
        ok, _ = energy_forms(cs, Ds)
        bad += not ok
    return bad


def coincid(w, t, u):
    S = len(w)
    l = 0
    while l < S - 1 and w[(t + l) % S] == w[(u + l) % S]:
        l += 1
    k, v = 1, 0
    while k < S and w[(t - k) % S] == w[(u - k) % S]:
        v += w[(t - k) % S]
        k += 1
    return l, v


def qstats(w):
    S = len(w)
    Q, best = 0, 1
    for t in range(S):
        for u in range(t + 1, S):
            l, v = coincid(w, t, u)
            val = 2 ** l * 3 ** v
            Q += val * val
            best = max(best, val)
    return Q, best


def part2_3():
    rng = random.Random(9)
    cyc_cnt = e_bad = pop_bad = 0
    ratios = []
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            S = len(cyc)
            if S < 3 or S > 90:
                continue
            w = [v & 1 for v in cyc]
            cyc_cnt += 1
            # 2. 随机连续分块
            for _ in range(5):
                p = rng.randint(2, min(6, S))
                cuts = sorted(rng.sample(range(S), p))
                cs, Ds = [], []
                for k in range(p):
                    a, b = cuts[k], cuts[(k + 1) % p]
                    seg = w[a:b] if b > a else w[a:] + w[:b]
                    c, l, r = block(seg)
                    cs.append(c)
                    Ds.append(2 ** l - 3 ** r)
                ok, E = energy_forms(cs, Ds)
                if not ok or E == 0:
                    e_bad += 1
            # 3. 2 进加权能量
            Q, best = qstats(w)
            X, m = max(cyc), min(cyc)
            if S * S * (X - m) ** 2 < 4 * Q or (X - m) < best:
                pop_bad += 1
            ratios.append((2 * math.sqrt(Q) / S) / best)
    return cyc_cnt, e_bad, pop_bad, ratios


def mech(S, R, rho=0.0):
    b = S / R
    return [math.floor((t + 1) / b + rho) - math.floor(t / b + rho) for t in range(S)]


def part4():
    rng = random.Random(11)
    rows = []
    for S in (40, 80, 160):
        R = int(S / math.log2(3))
        rr = []
        for _ in range(20):
            pos = set(rng.sample(range(S), R))
            w = [1 if t in pos else 0 for t in range(S)]
            Q, best = qstats(w)
            rr.append((2 * math.sqrt(Q) / S) / best)
        Qm, bm = qstats(mech(S, R, 0.3))
        rows.append((S, R, max(rr), (2 * math.sqrt(Qm) / S) / bm))
    return rows


def main():
    print(f"1. 随机块族 3000 组：Lagrange、距离、加权方差三种形式{'全部一致' if part1() == 0 else '有不一致'}")
    n, eb, pb, rat = part2_3()
    print(f"2. 3x+q 循环（q <= 201，3 <= S <= 90）{n} 个，每个 5 种随机连续分块：形式一致且 E > 0"
          f"{'全部成立' if eb == 0 else f' 失败 {eb}'}")
    print(f"3. 同一批循环：S^2 (X-m)^2/4 >= Q 与 X - m >= 单对界{'全部成立' if pb == 0 else f' 失败 {pb}'}；"
          f"(L2 界)/(单对界) 最大 {max(rat):.3f}，中位数 {sorted(rat)[len(rat)//2]:.3f}")
    print("4. 只看串（不要求整除）：(L2 界)/(单对界)")
    for S, R, rr, rm in part4():
        print(f"   S={S:3d} R={R:3d}  随机串最大 {rr:.3f}  机械串 {rm:.3f}")


if __name__ == "__main__":
    main()
