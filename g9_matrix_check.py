"""循环的矩阵形式 M n = b，M = 2P - I - 2H = 2P - Lambda（G9-commutator.md 第 12 节）。

(P n)_i = n_{i+1}，H = diag(b)，Lambda = diag(3^{b_i})。
1. det M = (-1)^{S+1} ... 只核对 |det M| = |D|；Smith 标准形 = diag(1,...,1,|D|)。
2. 整数左向量 y_j = 2^j 3^{R - r'_j}（r'_j = b_1..b_j 中 1 的个数）满足 y M = ±D e_0（伴随矩阵的一行 = 闭游走）。
3. M 1 = 1 - 2b，故 u = 2n + 1 满足 M u = 1；有理循环 n = M^{-1} b = c_t / D。
4. 规范变换 g_t = 3^{r_t - R t / S}：n_t / g_t ∈ [A, A e^Δ]，A = (sum_t b_t/(3 g_t)) / (e^Δ - 1)。
运行：python -B g9_matrix_check.py
"""
import math
import random
from fractions import Fraction

from mpmath import mp, mpf, power, exp, log
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from g3_negation_check import cycles_3xq

mp.dps = 60


def build_M(b):
    S = len(b)
    M = [[0] * S for _ in range(S)]
    for i in range(S):
        M[i][(i + 1) % S] += 2
        M[i][i] -= 3 ** b[i]
    return M


def det_int(M):
    return Matrix(M).det()


def rational_cycle(b):
    S, R = len(b), sum(b)
    D = 2 ** S - 3 ** R
    c, j = 0, 0
    for t in range(S):
        if b[t]:
            c += 2 ** t * 3 ** (R - 1 - j)
            j += 1
    cs = [c]
    for t in range(S - 1):
        cs.append((3 ** b[t] * cs[-1] + b[t] * D) // 2)
    return D, [Fraction(x, D) for x in cs]


def check_word(b, snf=False):
    S, R = len(b), sum(b)
    M = build_M(b)
    D, xs = rational_cycle(b)
    bad = []
    if abs(det_int(M)) != abs(D):
        bad.append("det")
    if snf:
        d = smith_normal_form(Matrix(M), domain=ZZ)
        diag = sorted(abs(d[i, i]) for i in range(S))
        if diag != [1] * (S - 1) + [abs(D)]:
            bad.append("snf")
    # 2. 左向量
    y, rp = [], 0
    for j in range(S):
        if j >= 1:
            rp += b[j]
        y.append(2 ** j * 3 ** (R - rp))
    # 闭合：j = S 对应 j = 0，需 r'_0 = 0 的约定，检验 y M
    yM = [sum(y[i] * M[i][k] for i in range(S)) for k in range(S)]
    if any(yM[k] for k in range(1, S)) or abs(yM[0]) != abs(D) * 3 ** b[0]:
        bad.append("left")
    # 3.
    for i in range(S):
        lhs = 2 * xs[(i + 1) % S] - 3 ** b[i] * xs[i]
        if lhs != b[i]:
            bad.append("Mn=b")
            break
        u, u1 = 2 * xs[i] + 1, 2 * xs[(i + 1) % S] + 1
        if 2 * u1 - 3 ** b[i] * u != 1:
            bad.append("Mu=1")
            break
    # 4.
    if D > 0:
        r, g = 0, []
        for t in range(S):
            g.append(power(3, mpf(r) - mpf(R) * t / S))
            r += b[t]
        Delta = S * log(2) - R * log(3)
        A = sum(mpf(b[t]) / (3 * g[t]) for t in range(S)) / (exp(Delta) - 1)
        ratios = [mpf(xs[t].numerator) / xs[t].denominator / (g[t] * A) for t in range(S)]
        eps = mpf(10) ** -40
        if min(ratios) < 1 - eps or max(ratios) > exp(Delta) * (1 + eps):
            bad.append("gauge")
        return bad, float(max(ratios) / min(ratios)), float(exp(Delta))
    return bad, None, None


def main():
    rng = random.Random(23)
    bad_total = 0
    n = 0
    for _ in range(300):
        S = rng.randint(3, 28)
        R = rng.randint(1, S - 1)
        pos = set(rng.sample(range(S), R))
        b = [1 if t in pos else 0 for t in range(S)]
        bad, _, _ = check_word(b, snf=(S <= 14))
        bad_total += bool(bad)
        n += 1
    print(f"1-4. 随机串 {n} 个（S <= 28，S <= 14 的另算 Smith 标准形）："
          f"{'全部成立' if bad_total == 0 else f'失败 {bad_total}'}")
    cyc_bad, tight = 0, []
    cnt = 0
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            S = len(cyc)
            if S < 2 or S > 60:
                continue
            b = [v & 1 for v in cyc]
            bad, spread, eD = check_word(b)
            # 整数循环：n = q x
            D, xs = rational_cycle(b)
            if any(q * xs[t] != cyc[t] for t in range(S)):
                bad.append("q")
            cyc_bad += bool(bad)
            cnt += 1
            if spread is not None:
                tight.append(math.log(spread) / math.log(eD))
    tight.sort()
    print(f"3x+q 循环 {cnt} 个（q <= 201，S <= 60）：n = q M^-1 b、M u = q·1、规范区间 "
          f"{'全部成立' if cyc_bad == 0 else f'失败 {cyc_bad}'}")
    print(f"   log(max/min of n_t/g_t) / Δ：中位数 {tight[len(tight) // 2]:.3f}，最大 {tight[-1]:.3f}（界为 1）")


if __name__ == "__main__":
    main()
