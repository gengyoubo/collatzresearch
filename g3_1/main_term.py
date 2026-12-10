"""G3.1 数值（一）：主项 M(S, R) = C(S, R) / D，D = 2^S − 3^R。

对应 Lean：`G3_1.mainTerm_eq`（主项 = #串 / D），#串 = C(S, R)。
范围：实位锥 3^R < 2^S、S ≤ 2R，S ≤ SMAX。
每个本原循环对应 S 个串（它的 S 个旋转），所以「期望循环个数」= M / S。

输出：
  main_term_by_S.csv   每个 S：锥内 R 的个数、max log2 M、对应 R、Σ_R M、Σ_R M/S
  main_term_ge1.csv    所有 M ≥ 1 的 (S, R)
  main_term_summary.txt
用法：python main_term.py [SMAX]   （在 g3_1 目录下运行）
"""
import csv
import math
import sys

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
# 实位锥的参数 m：循环所有元素 ≥ m ⇒ 2^S·m^R ≤ (3m+1)^R（`cycle_min_bound`）。
# m = 1 就是 S ≤ 2R；非平凡循环不含 1、2，所以 m = 3 无条件成立。
LOGM = float(sys.argv[2]) if len(sys.argv) > 2 else 0.0   # log2 m
TAG = sys.argv[3] if len(sys.argv) > 3 else "m1"
LOG2_3 = math.log2(3)


import mpmath as mp

mp.mp.dps = 40
L23 = mp.log(3, 2)


def log2_comb(S: int, R: int) -> float:
    return (math.lgamma(S + 1) - math.lgamma(R + 1) - math.lgamma(S - R + 1)) / math.log(2)


def log2_D(S: int, R: int) -> tuple[float, float]:
    """log2(2^S − 3^R) = S + log2(1 − 2^(−δ))，δ = S − R·log2 3（高精度算 δ）。"""
    d = S - R * L23
    return float(S + mp.log(1 - mp.power(2, -d), 2)), float(d)


rows, ge1 = [], []
for S in range(1, SMAX + 1):
    # S ≤ R·log2(3 + 1/m)
    cone = math.log2(3 + 2.0 ** (-LOGM))
    Rmin = max(1, math.ceil(S / cone - 1e-12))
    Rmax = int(S / LOG2_3) + 1
    best, bestR, tot = -math.inf, None, 0.0
    cnt = 0
    for R in range(Rmin, Rmax + 1):
        if R * LOG2_3 >= S + 1e-9 and 3 ** R >= 2 ** S:
            continue
        if R * LOG2_3 > S - 1e-6 and 3 ** R >= 2 ** S:
            continue
        lD, d = log2_D(S, R) if R * LOG2_3 > S - 60 else (S + math.log2(1 - 2.0 ** (-(S - R * LOG2_3))), S - R * LOG2_3)
        if d <= 0:
            continue
        cnt += 1
        lm = log2_comb(S, R) - lD
        if lm > best:
            best, bestR = lm, R
        tot += 2.0 ** lm
        if lm >= 0:
            ge1.append((S, R, round(lD, 4), round(lm, 4), round(d, 8)))
    rows.append((S, cnt, round(best, 4) if cnt else "", bestR, tot, tot / S))

with open(f"main_term_by_S_{TAG}.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.writer(f)
    w.writerow(["S", "nR", "max_log2_M", "argmax_R", "sum_M", "sum_M_over_S"])
    w.writerows(rows)
with open(f"main_term_ge1_{TAG}.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.writer(f)
    w.writerow(["S", "R", "log2_D", "log2_M", "delta=S-R*log2(3)"])
    w.writerows(ge1)

out = []
say = lambda *a: (print(*a), out.append(" ".join(str(x) for x in a)))
say(f"SMAX = {SMAX}，锥参数 log2 m = {LOGM}（S ≤ R·log2(3 + 1/m) = {math.log2(3 + 2.0 ** (-LOGM)):.6f}·R）")
say(f"M ≥ 1 的 (S, R) 个数：{len(ge1)}；最大的 S：{max(r[0] for r in ge1) if ge1 else None}")
lastS = max((r[0] for r in ge1), default=0)
say("M ≥ 1 的最后几组：", ge1[-8:])
for S0 in (50, 100, 200, 300, 500, 1000, 2000):
    if S0 < SMAX:
        tail = sum(r[5] for r in rows if r[0] > S0)
        tailM = sum(r[4] for r in rows if r[0] > S0)
        say(f"S > {S0}：Σ M = {tailM:.4g}，期望循环数 Σ M/S = {tail:.4g}")
# 每段 S 的 max log2 M 的斜率（应接近 H(1/log2 3) − 1 ≈ −0.05）
for a, b in ((100, 1000), (1000, 3000), (3000, SMAX)):
    if b <= SMAX:
        pts = [(r[0], r[2]) for r in rows if a <= r[0] <= b and r[1]]
        n = len(pts)
        if n < 2:
            say(f"S ∈ [{a}, {b}]：锥内点太少，跳过斜率"); sl = 0.0; continue
        mx = sum(p[0] for p in pts) / n
        my = sum(p[1] for p in pts) / n
        sl = sum((p[0] - mx) * (p[1] - my) for p in pts) / sum((p[0] - mx) ** 2 for p in pts)
        say(f"S ∈ [{a}, {b}]：max_R log2 M 对 S 的斜率 ≈ {sl:.5f}")
p = 1 / LOG2_3
H = -p * math.log2(p) - (1 - p) * math.log2(1 - p)
say(f"理论斜率 H(1/log2 3) − 1 = {H - 1:.5f}")
SL = sl
# 最大 log2 M 出现在哪些 S（相对 S 的 0.05S 线之上）
worst = sorted([r for r in rows[50:] if r[1]], key=lambda r: r[2] - SL * r[0], reverse=True)[:10]
say("扣除线性趋势后最大的 10 个 S（S, max log2 M, R）：",
    [(r[0], r[2], r[3]) for r in worst])
with open(f"main_term_summary_{TAG}.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
