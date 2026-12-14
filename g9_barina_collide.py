"""反证模板：内积版上界与 Barina 下界对撞（G9-wedge.md 第 6 节）。

链条：x_i >= e^{-Delta} 2^{d_i} x_min（两侧权重界相除），
      Delta = sum ln(1 + 1/(3x_i)) < e^Delta * sum 2^{-d_i} / (3 x_min)，
      深度 M - m_i 模 R 两两不同余（m_i = R s_i - S i ≡ -S i），故 sum 2^{-d_i} <= R/(2 ln 2) + g/2。
于是 S/R - log2 3 < kappa / (3 B ln 2)，kappa = 1/(2 ln 2) ≈ 0.7213（粗版 kappa = 1，Hercher Thm 27 为 3/4）。
1. 在 3x+q 循环上核对三步（3x+q 中 x 换成 x/q）；
2. 求区间 (log2 3, log2 3 + kappa/(3 B ln 2)) 中分母最小的分数，即 R 的下界。
运行：python -B g9_barina_collide.py
"""
import math

import mpmath as mp

from g3_negation_check import cycles_3xq


def check_chain(QMAX=201, NMAX=3000):
    tot = bad = 0
    worst = 0.0
    for q in range(1, QMAX + 1, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, NMAX):
            S = len(cyc)
            w = [v & 1 for v in cyc]
            R = sum(w)
            if R == 0 or 2 ** S <= 3 ** R:
                continue
            pos = [t for t in range(S) if w[t]]
            m = [R * s - S * i for i, s in enumerate(pos)]
            M = max(m)
            d = [(M - v) / R for v in m]
            xs = [cyc[t] / q for t in pos]
            xmin = min(xs)
            Delta = S * math.log(2) - R * math.log(3)
            g = math.gcd(S, R)
            sd = sum(2 ** -v for v in d)
            tot += 1
            ok1 = all(x >= math.exp(-Delta) * 2 ** di * xmin * (1 - 1e-12) for x, di in zip(xs, d))
            ok2 = sd <= R / (2 * math.log(2)) + g / 2 + 1e-9
            ok3 = Delta < math.exp(Delta) * sd / (3 * xmin) * (1 + 1e-12)
            res = sorted((M - v) % R for v in m)
            ok4 = res == sorted(list(range(0, R, g)) * g)
            bad += not (ok1 and ok2 and ok3 and ok4)
            worst = max(worst, sd / (R / (2 * math.log(2)) + g / 2))
    return tot, bad, worst


def simplest(lo, hi):
    """开区间 (lo, hi)（0 < lo < hi）中分母最小的分数。"""
    n = mp.floor(lo)
    if n + 1 < hi:
        return int(n) + 1, 1
    p, q = simplest(1 / (hi - n), 1 / (lo - n))
    return int(n) * p + q, p


def main():
    tot, bad, worst = check_chain()
    print(f"3x+q 循环（q <= 201）{tot} 个：比值下界、深度两两不同余、深度和界、Delta 不等式"
          f"{'全部成立' if bad == 0 else f'失败 {bad}'}；sum 2^-d 与界 R/(2ln2)+g/2 之比最大 {worst:.3f}")
    mp.mp.dps = 80
    a = mp.log(3, 2)
    L2 = mp.log(2)
    print("\n验证界 B 与 R 的下界（S/R ∈ (log2 3, log2 3 + kappa/(3 B ln 2))）：")
    for e in (40, 60, 68, 71, 72):
        B = mp.mpf(2) ** e
        row = []
        for name, k in (("粗版 1", 1), ("Hercher 3/4", mp.mpf(3) / 4), ("本文 1/(2ln2)", 1 / (2 * L2))):
            S, R = simplest(a, a + k * (1 + mp.mpf(10) ** -15) / (3 * B * L2))
            row.append(f"{name}: R >= {R:,}")
        print(f"  B = 2^{e}：" + "；".join(row))
    for S, R in ((114208327604, 72057431991), (217976794617, 137528045312)):
        dl = mp.mpf(S) / R - a
        kth = dl * 3 * mp.mpf(2) ** 71 * L2
        print(f"  分数 {S}/{R}：B = 2^71 时要排除它需 kappa < {mp.nstr(kth, 6)}；"
              f"kappa = 1/(2ln2) 时需 B >= {mp.nstr(1 / (2 * L2) / kth, 6)} * 2^71")


if __name__ == "__main__":
    main()
