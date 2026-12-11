"""块结构（m-循环）的数值部分，配合 CollatzLean/BlockCycles.lean。

1. 检查 Lean 里的按步不变量 `traj_block`（随机轨道上精确整数验证）。
2. Baker 型假设 `LinFormLower c R₀` 实际需要多大的 c：c_R = log(3^R / D_R) / log R，
   D_R = 2^S − 3^R，S = ⌊R log₂3⌋ + 1（对给定 R 最小的正 D）。
3. m-循环长度下界 `mcycle_R_ge`：Stern–Brocot 下降找 Farey 邻居 p/q < log₂3 < p'/q'，
   右端满足 p' − q' log₂3 > m log₂(1 + 1/B)（即 3^{q'}(B+1)^m < 2^{p'}B^m）且 2mq' ≤ B，
   得 R ≥ q + q'、S ≥ p + p'。

用法：python block_cycles.py（在 g3_1 目录下）
输出：block_cycles_summary.txt、block_cycles.csv
"""
import csv
import math
import random

import mpmath as mp
import numpy as np

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


# 1. 不变量 2^j (x_j + x_j%2) B^{m_j} ≤ 3^{R_j} (n+1) (B+1)^{m_j}
random.seed(2)
bad = 0
tests = 0
for _ in range(3000):
    n = random.randrange(1, 10 ** 12)
    traj = [n]
    for _ in range(400):
        traj.append(T(traj[-1]))
    odd = [x for x in traj if x % 2 == 1]
    B = min(odd) if odd else 1
    R = m = 0
    for j in range(len(traj)):
        x = traj[j]
        tests += 1
        if not (2 ** j * (x + x % 2) * B ** m <= 3 ** R * (n + 1) * (B + 1) ** m):
            bad += 1
        if j + 1 < len(traj):
            R += x % 2
            m += 1 if (x % 2 == 0 and traj[j + 1] % 2 == 1) else 0
say(f"1. 不变量 traj_block：{tests} 个 (n, j) 精确检查，违反 {bad} 次。")

# 2. LinFormLower 需要的 c
mp.mp.dps = 50
alpha = mp.log(3) / mp.log(2)
Rs = np.arange(2, 2_000_001, dtype=np.float64)
a = float(alpha)
S = np.floor(Rs * a) + 1
lam = S * math.log(2) - Rs * math.log(3)  # > 0
cR = -np.log(np.expm1(lam)) / np.log(Rs)
i_all = int(np.argmax(cR))
mask = Rs >= 2966
i_big = int(np.argmax(np.where(mask, cR, -1)))
say(f"2. LinFormLower：R ∈ [2, 2·10^6] 中最大需要 c = {cR[i_all]:.3f}（R = {int(Rs[i_all])}）；"
    f"R ≥ 2966 中最大 c = {cR[i_big]:.3f}（R = {int(Rs[i_big])}）。Lean 定理只需要 c ≤ 200。")
# 小 R 用精确整数复核
mx = 0
for R in range(2, 3000):
    Sx = int(mp.floor(R * alpha)) + 1
    D = 2 ** Sx - 3 ** R
    assert D > 0 and 2 ** (Sx - 1) < 3 ** R
    mx = max(mx, (math.log(3) * R - math.log(D)) / math.log(R))
say(f"   精确整数复核 R < 3000：最大 c = {mx:.3f}。")

# 3. m-循环长度下界
mp.mp.dps = 120
alpha = mp.log(3) / mp.log(2)


def bracket(B, m):
    eps = m * mp.log(1 + mp.mpf(1) / B) / mp.log(2)
    p, q, P, Q = 1, 1, 2, 1  # p/q < α < P/Q
    assert P - Q * alpha > eps and 2 * m * Q <= B
    while True:
        dl = alpha * q - p  # > 0
        dr = P - alpha * Q  # > 0
        if p + P < alpha * (q + Q):
            # 左端连续右移
            j = int(mp.ceil(dl / dr)) - 1
            p, q = p + j * P, q + j * Q
        else:
            j_full = int(mp.ceil(dr / dl)) - 1
            j_eps = int(mp.ceil((dr - eps) / dl)) - 1  # 保持 P − Qα > eps
            j_sz = (B // (2 * m) - Q) // q  # 保持 2mQ ≤ B
            j = max(0, min(j_full, j_eps, j_sz))
            P, Q = P + j * p, Q + j * q
            if j < j_full:
                bracket.why = "ε" if j_eps <= j_sz else "2mq'≤B"
                break
    assert P * q == p * Q + 1
    assert P - Q * alpha > eps and 2 * m * Q <= B and p < q * alpha
    return p, q, P, Q


rows = []
say("3. m-循环长度下界（所有元素 ≥ B、块数 ≤ m ⇒ R ≥ q + q'，S ≥ p + p'）：")
for e in (20, 40, 68):
    B = 2 ** e
    for m in (1, 2, 10, 68, 91, 1000, 10 ** 6):
        if 2 * m > B:
            continue
        p, q, P, Q = bracket(B, m)
        exact = ""
        if Q * max(m, 1) < 3_000_000 and P < 6_000_000:
            ok = (3 ** Q * (B + 1) ** m < 2 ** P * B ** m) and 2 ** p < 3 ** q
            exact = f"（精确整数复核 {ok}）"
        rows.append(dict(log2B=e, m=m, p=p, q=q, P=P, Q=Q, R_ge=q + Q, S_ge=p + P))
        say(f"   B = 2^{e}, m = {m}: R ≥ {q + Q:,}，S ≥ {p + P:,}（卡在 {bracket.why}）{exact}")

with open("block_cycles.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0]))
    w.writeheader()
    w.writerows(rows)
with open("block_cycles_summary.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
