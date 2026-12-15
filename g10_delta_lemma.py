"""G10.md 第 8 节引理的数值核对。

引理：beta > 1，h = 1/beta，m, c > 0，(m/c)^h >= 2 时
  sum_{j>=1} 1/max(m, c j^beta) <= K c^{-h} m^{-(1-h)}，K = 1 + 2^{beta-1}/(beta-1)。
取 beta = 1/h_bin（h_bin 为 log_3 2 处的二元熵），在 (m, c) 网格上核对（求和精确截断 + 积分尾项）。
运行：python -B g10_delta_lemma.py
"""
import math

p = math.log(2) / math.log(3)
hb = -p * math.log2(p) - (1 - p) * math.log2(1 - p)
beta = 1 / hb
K = 1 + 2 ** (beta - 1) / (beta - 1)


def lhs(m, c):
    J = int((m / c) ** (1 / beta))
    head = sum(1 / max(m, c * j ** beta) for j in range(1, J + 2))
    # 尾项 j >= J+2：c j^beta >= m，用积分上界 (精确到 1e-6 相对误差以内足够)
    N = J + 2
    tail_hi = (N - 1) ** (1 - beta) / (c * (beta - 1))  # sum_{j>=N} j^-beta <= int_{N-1}^inf
    return head, tail_hi


worst = 0.0
bad = 0
for e in range(2, 41):
    for c in (1e-3, 1e-2, 0.1, 1.0, 10.0):
        m = 10.0 ** (e / 2)
        if (m / c) ** (1 / beta) < 2 or (m / c) ** (1 / beta) > 5e6:
            continue
        head, tail = lhs(m, c)
        rhs = K * c ** (-1 / beta) * m ** (-(1 - 1 / beta))
        r = (head + tail) / rhs
        worst = max(worst, r)
        bad += r > 1
print(f"beta = {beta:.6f}，1 - h = {1 - 1/beta:.6f}，K = {K:.3f}")
print(f"网格上 (左侧上界)/(右侧) 最大 {worst:.3f}，违反 {bad}")
