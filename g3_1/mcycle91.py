"""m ≤ 91 的自举链：复现 Hercher（arXiv:2201.00406）的论证结构，并检验一个更初等的变体。

外部输入（Lean 里只能作为假设）：
  X0 = 704·2^60：所有 n ≤ X0 都到 1（Barina 的计算验证）。
  上界 K < 1.4784·m·δ^m（Simons–de Weger，Baker 理论 + 格约化），δ = log₂3。

初等部分（每一步都可以在 Lean 里证明，本脚本只做数值）：
  (a) 块不等式（每块用自己的起点 a_i）：2^S/3^K ≤ ∏ (1 + 1/a_i)，
      故 0 < S − Kδ < ε := Σ log₂(1 + 1/a_i)。
  (b) 进位：块 i 有 k_i 个奇数步 ⇒ 2^{k_i} ≤ a_i + 1，u_i := log₂(a_i + 1) ≥ k_i。
  (c) 增长：2^{k_i}(a_{i+1} + 1) ≤ 3^{k_i}(a_i + 1) ⇒ u_{i+1} ≤ δ·u_i。
  (d) 窗口：取 u 最大的块 i*，u_{i*} ≥ K/m（因为 K = Σk_i ≤ Σu_i ≤ m·u_max）；
      往前数 t 块，u_{i*−t} ≥ u_{i*}/δ^t ≥ K/(m δ^t)。
      于是 ε ≤ [(m − m₂)·log₂(1 + 1/X0)] + Σ_{t<m₂} log₂(1 + 1/(2^{K/(mδ^t)} − 1))。
  (e) 连分数：0 < S − Kδ < ε ⇒ K ≥ q_min(ε)（Stern–Brocot 求上方最佳逼近）。
  自举：K ≥ K_low ⇒ ε(K) ≤ ε(K_low) ⇒ K ≥ q_min(ε(K_low))；重复直到不再增长，
  与上界比较。

变体 H：用 Hercher Theorem 21 的原式（含 97/54 常数）代替 (d)，只做对照。
输出：mcycle91_summary.txt
"""
import math

import mpmath as mp

mp.mp.dps = 150
delta = mp.log(3) / mp.log(2)
LN2 = mp.log(2)
X0 = mp.mpf(704) * mp.mpf(2) ** 60
out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


def q_min(eps):
    """最小的 q ≥ 1，使存在整数 S 满足 0 < S − qδ < eps。"""
    p, q, P, Q = 1, 1, 2, 1
    if P - Q * delta < eps:
        return 1
    while True:
        dl = delta * q - p
        dr = P - delta * Q
        if p + P < delta * (q + Q):
            j = int(mp.ceil(dl / dr)) - 1
            p, q = p + j * P, q + j * Q
        else:
            j_full = int(mp.ceil(dr / dl)) - 1
            # 第一个使 dr − j·dl < eps 的 j
            j_hit = int(mp.floor((dr - eps) / dl)) + 1
            if j_hit <= j_full:
                return Q + j_hit * q
            P, Q = P + j_full * p, Q + j_full * q


def eps_mine(K, m):
    """变体 (d)：对 m₂ 取最优。"""
    best = mp.inf
    small = mp.log(1 + 1 / X0) / LN2
    for m2 in range(0, m + 1):
        e = (m - m2) * small
        for t in range(m2):
            u = mp.mpf(K) / (m * delta ** t)
            a = mp.mpf(2) ** u - 1
            if a < X0:  # 窗口内的块起点也至少是 X0
                a = X0
            e += mp.log(1 + 1 / a) / LN2
        best = min(best, e)
    return best


def eps_hercher(K, m):
    """Hercher Theorem 21：δ < (K+L)/K < δ + (1/(K·3 log 2))·(...)，换成 S − Kδ 的上界。"""
    best = mp.mpf(97 * m + 73) / (54 * X0) / (3 * LN2)  # m₂ = 0（Corollary 17 型）
    for m2 in range(1, m + 1):
        if (delta ** m2 - 1) / (delta - 1) * mp.log(mp.mpf(162) / 97 * X0) / LN2 > mp.mpf(m2) / m * K:
            break
        v = mp.mpf(m2) / m * K * (delta - 1) / (delta ** m2 - 1)
        A = mp.mpf(2) ** v - 1
        inner = mp.mpf(97 * (m - m2) + 73) / (54 * X0) + 3 / A + 3 * (m2 - 1) / A ** delta
        best = min(best, inner / (3 * LN2))
    return best


def bootstrap(m, epsf, K0=1):
    K = K0
    hist = []
    U = 1.4784 * m * float(delta) ** m
    for _ in range(60):
        if K > U:  # 已经超过上界，矛盾，不必再算（再算 ε 会小到超出精度）
            break
        e = epsf(K, m)
        K2 = q_min(e)
        hist.append((K, float(e), K2))
        if K2 <= K:
            break
        K = K2
    return K, hist


say(f"X0 = 704·2^60 ≈ {float(X0):.3e}")
for name, f in (("初等变体 (d)", eps_mine), ("Hercher Thm 21", eps_hercher)):
    say(f"== {name} ==")
    worst = None
    for m in range(1, 92):
        K, hist = bootstrap(m, f)
        U = 1.4784 * m * float(delta) ** m
        ok = K > U
        if not ok or m in (1, 10, 68, 76, 85, 90, 91):
            say(f"  m = {m:2d}: 自举后 K ≥ {float(K):.3e}，上界 {U:.3e}，{'矛盾 ✓' if ok else '不够 ✗'}"
                f"（{len(hist)} 轮）")
        if not ok and worst is None:
            worst = m
    say(f"  第一个不够的 m：{worst}")
    m = 92
    K, hist = bootstrap(m, f)
    say(f"  m = 92：自举后 K ≥ {float(K):.3e}，上界 {1.4784 * m * float(delta) ** m:.3e}")

m = 91
K, hist = bootstrap(m, eps_mine)
say("初等变体在 m = 91 的自举过程（K_low → ε → 新下界）：")
for K0, e, K2 in hist:
    say(f"  K ≥ {float(K0):.3e} → ε ≤ {e:.3e} → K ≥ {float(K2):.3e}")
with open("mcycle91_summary.txt", "w", encoding="utf-8") as fh:
    fh.write("\n".join(out) + "\n")


# ===== 修正版 =====
# Hercher Theorem 21 的证明里，窗口中除第一个以外的极小值，用的是
#   n_{j+l} < n_j^{δ^l} ≤ n_j^δ  ⇒  T(n_{j+l}) < 3/(2^v − 1)^δ，
# 由上界推不出 T 的上界（T < 3/n 需要 n 的下界），且 δ^l ≤ δ 只在 l ≤ 1 成立。
# 有效的窗口：取 u 最大的块 i*，往前 u_{i*−t} ≥ u_{i*}/δ^t ≥ K/(mδ^t)（u_{i+1} ≤ δu_i 反过来用）。
# 窗口外的 m − m₂ 个连续极小值用 Theorem 14：Σ T < (97(m−m₂)+73)/(54 X0)。
def eps_fixed(K, m):
    best = mp.mpf(97 * m + 73) / (54 * X0) / (3 * LN2)
    for m2 in range(1, m + 1):
        inner = mp.mpf(97 * (m - m2) + 73) / (54 * X0) if m2 < m else mp.mpf(0)
        for t in range(m2):
            u = mp.mpf(K) / (m * delta ** t)
            a = max(mp.mpf(2) ** u - 1, X0)
            inner += 3 / a
        best = min(best, inner / (3 * LN2))
    return best


say("== 修正版（有效窗口 + Theorem 14 常数）==")
first_bad = None
for m in range(1, 93):
    K, hist = bootstrap(m, eps_fixed)
    U = 1.4784 * m * float(delta) ** m
    ok = K > U
    if not ok and first_bad is None:
        first_bad = m
    if not ok or m in (1, 68, 76, 85):
        say(f"  m = {m:2d}: 自举后 K ≥ {float(K):.3e}，上界 {U:.3e}，{'矛盾 ✓' if ok else '不够 ✗'}")
say(f"  第一个不够的 m：{first_bad}")
with open("mcycle91_summary.txt", "w", encoding="utf-8") as fh:
    fh.write("\n".join(out) + "\n")


# 乐观对照：窗口外用 Corollary 19（C++ 验证，平均 T ≤ 1/X0），并忽略边界项。
def eps_fixed_c19(K, m):
    best = mp.mpf(m) / X0 / (3 * LN2)
    for m2 in range(1, m + 1):
        inner = mp.mpf(m - m2) / X0
        for t in range(m2):
            u = mp.mpf(K) / (m * delta ** t)
            inner += 3 / max(mp.mpf(2) ** u - 1, X0)
        best = min(best, inner / (3 * LN2))
    return best


say("== 修正版 + Corollary 19 常数（乐观，忽略边界项）==")
first_bad = None
for m in range(80, 93):
    K, hist = bootstrap(m, eps_fixed_c19)
    U = 1.4784 * m * float(delta) ** m
    if K <= U and first_bad is None:
        first_bad = m
    say(f"  m = {m:2d}: K ≥ {float(K):.3e}，上界 {U:.3e}，{'矛盾 ✓' if K > U else '不够 ✗'}")
say(f"  第一个不够的 m：{first_bad}")
with open("mcycle91_summary.txt", "w", encoding="utf-8") as fh:
    fh.write("\n".join(out) + "\n")


# ===== 勘误后的 Theorem 21（Hercher 2026 勘误补上了窗口内的界）=====
# 一般情形用 (97(m−m₂)+73)/(54X0)，m₂ = m−1 用 3/X0，m₂ = m 没有 X0 项。
def eps_corrigendum(K, m):
    best = mp.mpf(97 * m + 73) / (54 * X0) / (3 * LN2)
    for m2 in range(1, m + 1):
        if (delta ** m2 - 1) / (delta - 1) * mp.log(mp.mpf(162) / 97 * X0) / LN2 > mp.mpf(m2) / m * K:
            break
        v = mp.mpf(m2) / m * K * (delta - 1) / (delta ** m2 - 1)
        A = mp.mpf(2) ** v - 1
        if m2 == m:
            outside = 0
        elif m2 == m - 1:
            outside = 3 / X0
        else:
            outside = mp.mpf(97 * (m - m2) + 73) / (54 * X0)
        inner = outside + 3 / A + 3 * (m2 - 1) / A ** delta
        best = min(best, inner / (3 * LN2))
    return best


say("== 勘误后的 Theorem 21（含 m₂ = m−1、m 的特殊情形）==")
first_bad = None
for m in range(1, 93):
    K, hist = bootstrap(m, eps_corrigendum)
    U = 1.4784 * m * float(delta) ** m
    if K <= U and first_bad is None:
        first_bad = m
    if m >= 85 or K <= U:
        say(f"  m = {m:2d}: K ≥ {float(K):.3e}，上界 {U:.3e}，{'矛盾 ✓' if K > U else '不够 ✗'}")
say(f"  第一个不够的 m：{first_bad}")
K, hist = bootstrap(91, eps_corrigendum)
say("  m = 91 的自举过程：" + " → ".join(f"{float(k):.3g}" for k, _, _ in hist) + f" → {float(K):.3g}")
with open("mcycle91_summary.txt", "w", encoding="utf-8") as fh:
    fh.write("\n".join(out) + "\n")
