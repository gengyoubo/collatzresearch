"""θ 零和形式的数值检查。

设 gcd(S, R) = 1，D = 2^S − 3^R，在 ℤ/D 里取 θ = 2^a·3^{−b}（aR = bS + 1），则 θ^R = 2、θ^S = 3
（Lean：`AlgebraBridge.bridge_zmod`）。串 w 的常数项
    c(w) = Σ_{第 m 个奇数步在位置 k_m} 2^{k_m}·3^{R−1−m}  ≡  Σ_m θ^{R·k_m + S·(R−1−m)}  (mod D)。
（Lean：`ThetaZeroSum.wRem_theta`。）所以 D ∣ c ⇔ R 个 θ 的幂相加为 0。

指数 e = R·k + S·j（0 ≤ k < S，0 ≤ j < R）恰好遍历 ℤ/RS 一次（中国剩余定理），
所以"单项式集合" M = {2^k·3^j mod D} 有 RS 个元素，串对应 M 里一条**单调格路**：
k 递增、j 从 R−1 递减到 0，每个 j 恰好一项。

本脚本比较三种计数（都是模 D 的零和个数）：
  (A) 任意 R 元子集 ⊂ M        期望 ≈ C(RS, R)/D
  (B) 截面：每个 j 选一个 k      期望 ≈ S^R / D
  (C) 单调格路（就是串）         期望 ≈ C(S, R)/D
对 D 小的 (S, R) 用 DP 精确算 (A)、(B)、(C)；(C) 就是真实解数。
另外验证 c(w) ≡ Σθ^e 对随机串成立，并给出 ord_D(θ) = |⟨2, 3⟩|。

用法：python theta_zero_sum.py   （在 g3_1 目录下运行）
输出：theta_zero_sum.csv、theta_zero_sum_summary.txt
"""
import csv
import math
import random
from math import comb, gcd

import numpy as np

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


def theta_of(S, R):
    D = 2 ** S - 3 ** R
    # aR = bS + 1，a, b ≥ 0
    a = pow(R, -1, S)  # aR ≡ 1 mod S
    b = (a * R - 1) // S
    assert a * R == b * S + 1
    t = pow(2, a, D) * pow(pow(3, -1, D), b, D) % D
    assert pow(t, R, D) == 2 % D and pow(t, S, D) == 3 % D
    return D, t


def c_of(bits):
    c = 0
    for k, b in enumerate(bits):
        c = 3 ** b * c + b * 2 ** k
    return c


def mult_order(t, D, cap=10 ** 7):
    x, k = t % D, 1
    while x != 1:
        x = x * t % D
        k += 1
        if k > cap:
            return None
    return k


def count_subsets(vals, R, D):
    """(A) 任意 R 元子集的零和个数（浮点计数）。"""
    f = np.zeros((R + 1, D))
    f[0, 0] = 1
    for v in vals:
        for j in range(R, 0, -1):
            f[j] += np.roll(f[j - 1], v)
    return f[R, 0]


def count_transversal(cls, D):
    """(B) 每类恰选一个的零和个数。cls: 每类的取值列表。"""
    f = np.zeros(D)
    f[0] = 1
    for vals in cls:
        g = np.zeros(D)
        for v in vals:
            g += np.roll(f, v)
        f = g
    return f[0]


def count_paths(S, R, D):
    """(C) 串（单调格路）的零和个数，精确整数 DP。"""
    f = np.zeros((R + 1, D), dtype=np.int64)
    f[0, 0] = 1
    for k in range(S):
        t = pow(2, k, D)
        for j in range(min(k + 1, R), 0, -1):
            idx = (3 * np.arange(D) + t) % D
            np.add.at(f[j], idx, f[j - 1])
    return int(f[R, 0])


rows = []
random.seed(1)
for S in range(5, 23):
    for R in range(1, S):
        if not (3 ** R < 2 ** S and 2 ** S * 3 ** R <= 10 ** R) or gcd(S, R) != 1:
            continue
        D, t = theta_of(S, R)
        # 验证 c(w) ≡ Σ θ^e
        for _ in range(20):
            pos = sorted(random.sample(range(S), R))
            bits = [0] * S
            for p in pos:
                bits[p] = 1
            lhs = c_of(bits) % D
            rhs = sum(pow(t, R * k + S * (R - 1 - m), D) for m, k in enumerate(pos)) % D
            assert lhs == rhs, (S, R)
        # 指数集合 {Rk + Sj} 是 ℤ/RS 的完全剩余系
        assert len({(R * k + S * j) % (R * S) for k in range(S) for j in range(R)}) == R * S
        ordt = mult_order(t, D)
        row = dict(S=S, R=R, D=D, ord_theta=ordt,
                   log2D=math.log2(D),
                   log2_subsets=math.log2(comb(R * S, R)),
                   log2_transversal=R * math.log2(S),
                   log2_paths=math.log2(comb(S, R)))
        if D <= 600_000:
            M = [[pow(2, k, D) * pow(3, j, D) % D for k in range(S)] for j in range(R)]
            flat = [v for col in M for v in col]
            row["N_subsets"] = count_subsets(flat, R, D) if R * S * R * D <= 3e9 else ""
            row["N_transversal"] = count_transversal(M, D)
            # 单调格路 = 串：直接用 c 的递推做 DP
            row["N_paths"] = count_paths(S, R, D)
        rows.append(row)

keys = ["S", "R", "D", "ord_theta", "log2D", "log2_subsets", "log2_transversal", "log2_paths",
        "N_subsets", "N_transversal", "N_paths"]
with open("theta_zero_sum.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=keys)
    w.writeheader()
    for r in rows:
        w.writerow({k: r.get(k, "") for k in keys})

say("c(w) ≡ Σθ^e 在全部 (S, R) 的随机串上验证通过；{Rk + Sj} 是 ℤ/RS 的完全剩余系。")
say("(S, R): D, ord θ | 期望 log2(#/D)：子集 / 截面 / 串 | 精确零和数：子集 / 截面 / 串")
for r in rows:
    e = (r["log2_subsets"] - r["log2D"], r["log2_transversal"] - r["log2D"], r["log2_paths"] - r["log2D"])
    ex = ""
    if "N_paths" in r:
        ns = r["N_subsets"]
        ex = (f" | {ns:.3g}" if ns != "" else " | -") + f" / {r['N_transversal']:.3g} / {r['N_paths']}"
    say(f"({r['S']}, {r['R']}): D={r['D']}, ordθ={r['ord_theta']} | {e[0]:+.1f} / {e[1]:+.1f} / {e[2]:+.1f}{ex}")

# 渐近：三种计数相对 D 的指数（S 大时）
say("渐近（R/S = 1/log2 3）：log2(#/D)/S")
for S in (100, 1000, 10000):
    R = round(S / math.log2(3))
    while 3 ** R >= 2 ** S:
        R -= 1
    l2D = S  # D ≈ 2^S（数量级）
    say(f"  S={S}: 子集 {(math.log2(comb(R * S, R)) - l2D) / S:+.3f}，截面 {(R * math.log2(S) - l2D) / S:+.3f}，"
        f"串 {(math.log2(comb(S, R)) - l2D) / S:+.3f}")
with open("theta_zero_sum_summary.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
