"""间隙路线的障碍：特征和方法的误差有多大？

N_0 = #{串 w : D | c(w)} = (1/D) Σ_a Σ_w e(a·c(w)/D)。
任何"逐个频率估计再用三角不等式"的方法，误差至少是
    E_tri = (1/D) Σ_{a≠0} |Σ_w e(a c(w)/D)|，
而要证 N_0 = 0（计入旋转类后），需要误差 < S。
本脚本对小 (S, R) 精确算出 c mod D 的分布，FFT 得到所有 |Σ_w e(a c/D)|，比较：
    log2 C(S,R)、log2 E_tri、log2 sqrt(C)、真实 |N_0 − C/D|、所需阈值 S。
另给出每个频率的平均 |sum_a|^2 / C（≈ 1 即平方根抵消）。
输出：gap_barrier.csv、gap_barrier_summary.txt
"""
import csv
import math
from math import comb, gcd

import numpy as np


def dist(S, R, D):
    f = np.zeros((R + 1, D), dtype=np.int64)
    f[0, 0] = 1
    idx3 = (3 * np.arange(D)) % D
    for k in range(S):
        t = pow(2, k, D)
        for j in range(min(k + 1, R), 0, -1):
            np.add.at(f[j], (idx3 + t) % D, f[j - 1])
    return f[R]


rows, out = [], []
for S in range(5, 27):
    for R in range(1, S):
        if not (3 ** R < 2 ** S and 2 ** S * 3 ** R <= 10 ** R) or gcd(S, R) != 1:
            continue
        D = 2 ** S - 3 ** R
        if D > 3_000_000:
            continue
        N = dist(S, R, D).astype(float)
        C = comb(S, R)
        F = np.fft.fft(N)  # F[a] = Σ_r N_r e(-a r/D)
        absF = np.abs(F[1:])
        Etri = absF.sum() / D
        meansq = (absF ** 2).mean() / C
        rows.append(dict(S=S, R=R, D=D, log2C=math.log2(C), log2_Etri=math.log2(Etri),
                         log2_sqrtC=0.5 * math.log2(C), N0=int(round(N[0])), main=C / D,
                         mean_sq_over_C=meansq, max_over_sqrtC=absF.max() / math.sqrt(C)))

with open("gap_barrier.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0]))
    w.writeheader()
    w.writerows(rows)

out.append("(S, R) D | log2 C | log2 E_tri（三角不等式误差）| log2 √C | 主项 C/D | 真实 N_0 | 所需 < S | 平均|sum|²/C | max|sum|/√C")
for r in rows:
    out.append(f"({r['S']}, {r['R']}) D={r['D']} | {r['log2C']:.1f} | {r['log2_Etri']:.1f} | {r['log2_sqrtC']:.1f} | "
               f"{r['main']:.3f} | {r['N0']} | {math.log2(r['S']):.1f} | {r['mean_sq_over_C']:.2f} | {r['max_over_sqrtC']:.1f}")
xs = [r["log2C"] for r in rows]
ys = [r["log2_Etri"] for r in rows]
n = len(xs)
mx, my = sum(xs) / n, sum(ys) / n
slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
out.append(f"拟合 log2 E_tri ≈ {slope:.3f}·log2 C + {my - slope * mx:.2f}")
print("\n".join(out))
with open("gap_barrier_summary.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
