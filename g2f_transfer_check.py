"""排序下界经旋转公式传给最小元（G2F-transfer.md）。

对 3x+q 循环（q=1 即 Collatz），从最小元起，奇数切口高度 m_i = R s_i - S i，
深度 d_i = (max m - m_i)/R，N_y = #{i : d_i <= y}。核对与测量：
  1. 旋转公式的比值界：x_i <= e^Delta 2^{d_i} x_min（等价于两侧权重界）；
  2. 传递量 Q = max_y 2^{-y} N_y^beta (ln(2+N_y))^{beta/2}，beta = 1/h；
     传递不等式为 x_min >= c e^{-Delta} Q；
  3. 顶部占据 N_1（深度 <= 1 的奇数点个数）的分布：它决定 Q 能否增长。
运行：python -B g2f_transfer_check.py
"""
import math
from g3_negation_check import cycles_3xq

p = math.log(2) / math.log(3)
h = -p * math.log2(p) - (1 - p) * math.log2(1 - p)
BETA = 1 / h


def profile(q, cyc):
    S = len(cyc)
    w = [v & 1 for v in cyc]
    R = sum(w)
    pos = [t for t in range(S) if w[t]]
    m = [R * s - S * i for i, s in enumerate(pos)]
    M = max(m)
    d = [(M - v) / R for v in m]
    xs = [cyc[t] for t in pos]
    Delta = S * math.log(2) - R * math.log(3)
    return S, R, d, xs, Delta


def main():
    rows = []
    ok = True
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            if len(cyc) < 4:
                continue
            S, R, d, xs, Delta = profile(q, cyc)
            xmin = min(xs)
            # 1. 比值界（对 3x+q 同样成立：旋转分子公式只差整体因子 q）
            for x, di in zip(xs, d):
                if x > math.exp(Delta) * 2 ** di * xmin * (1 + 1e-12):
                    ok = False
            ds = sorted(d)
            Q = max(2 ** (-y) * (j + 1) ** BETA * math.log(3 + j) ** (BETA / 2)
                    for j, y in enumerate(ds))
            N1 = sum(1 for v in d if v <= 1)
            rows.append((q, S, R, xmin, Q, N1, max(d)))
    print(f"3x+q 循环（q <= 201，S >= 4）{len(rows)} 个；比值界 x_i <= e^Delta 2^(d_i) x_min：{'全部成立' if ok else '有违反'}")
    big = [r for r in rows if r[2] >= 20]
    print(f"R >= 20 的 {len(big)} 个：")
    print(f"  传递量 Q：中位数 {sorted(r[4] for r in big)[len(big)//2]:.2f}，最大 {max(r[4] for r in big):.2f}")
    print(f"  顶部占据 N_1：中位数 {sorted(r[5] for r in big)[len(big)//2]}，最大 {max(r[5] for r in big)}，"
          f"N_1/R 最大 {max(r[5]/r[2] for r in big):.3f}")
    print(f"  跨度 W：中位数 {sorted(r[6] for r in big)[len(big)//2]:.2f}")
    print(f"  x_min / Q：最小 {min(r[3]/r[4] for r in big):.2f}，中位数 {sorted(r[3]/r[4] for r in big)[len(big)//2]:.1f}")
    print("  R^beta 作对照：R=20 时 {:.1f}，R=100 时 {:.1f}".format(20 ** BETA, 100 ** BETA))


if __name__ == "__main__":
    main()
