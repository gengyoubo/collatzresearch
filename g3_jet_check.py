"""G8-abc 第 1 节三切口二阶系数 V_i 被 D 的幂整除的情况（G3.2-negation.md 第 7 节）。

3x+q 循环的奇数点 x_i（合并映射），2^{a_i} x_{i+1} = 3 x_i + q。
从第 i 个奇数点切开，C_i(Y) = sum_j 2^{p_{i,j}} Y^{R-1-j}，q C_i(3) = D x_i。
F_i(Y) = q C_i(Y) - x_i (2^S - Y^R)，f_{i,k} = [Z^k] F_i(3+Z)，V_i = f_{i,2}。
三切口恒等式（G8-abc 式 (1) 的 q 版本）：
  2^{a_i+a_{i+1}} V_{i+2} - 6 * 2^{a_i} V_{i+1} + 9 V_i = D x_i - q R 3^{R-1}.

对 p | D、p <= 10^6 且 p 不整除 6qR，统计：
  命中 p | V_i 的次数（随机期望 1/p），p^{k+1} | V_i（k = v_p(D)）的次数（期望 1/p^{k+1}），
  连续三个切口同时被 p 整除（式 (2) 断言为 0）；
另给出 log|V_i| - log D 与 log gcd(D*, V_i) / log D*，D* 为 D 中与 6qR 互质的部分。

运行：python -B g3_jet_check.py
"""
import math
import random
from math import comb
from sympy import factorint
from g3_negation_check import cycles_3xq, lift, primitive_word

PMAX = 10 ** 6


def odd_cuts(q, cyc):
    """返回 (S, R, 奇数点列表 x_i, 每个奇数点切开后 1 的位置列表, a_i)。"""
    S = len(cyc)
    bits = [v & 1 for v in cyc]
    R = sum(bits)
    idx = [t for t in range(S) if bits[t]]
    xs, pos, a = [], [], []
    for k, t in enumerate(idx):
        xs.append(cyc[t])
        pos.append([(u - t) % S for u in sorted(idx, key=lambda u: (u - t) % S)])
        nxt = idx[(k + 1) % R]
        a.append((nxt - t) % S or S)
    return S, R, xs, pos, a


def V_of(q, S, R, x, p):
    D = 2 ** S - 3 ** R
    c0 = sum(2 ** p[j] * 3 ** (R - 1 - j) for j in range(R))
    assert q * c0 == D * x
    v = q * sum(2 ** p[j] * comb(R - 1 - j, 2) * 3 ** (R - 3 - j) for j in range(R) if R - 1 - j >= 2)
    return v + x * comb(R, 2) * 3 ** (R - 2)


def study(label, cycles):
    stats = dict(cuts=0, hit=0, exp_hit=0.0, hi=0, exp_hi=0.0, triple=0, idok=True,
                 rel=[], share=[], prime_cuts=0)
    for q, cyc in cycles:
        S, R, xs, pos, a = odd_cuts(q, cyc)
        if R < 3:
            continue
        D = 2 ** S - 3 ** R
        V = [V_of(q, S, R, xs[i], pos[i]) for i in range(R)]
        for i in range(R):
            lhs = 2 ** (a[i] + a[(i + 1) % R]) * V[(i + 2) % R] - 6 * 2 ** a[i] * V[(i + 1) % R] + 9 * V[i]
            if lhs != D * xs[i] - q * R * 3 ** (R - 1):
                stats['idok'] = False
        # 逐素数统计只用 D 中不超过 PMAX 的素因子；D* 用 gcd 剥离，无需分解
        fD = factorint(D, limit=PMAX)
        good = {p: k for p, k in fD.items() if p <= PMAX and (6 * q * R) % p}
        Dstar = D
        g = math.gcd(Dstar, 6 * q * R)
        while g > 1:
            Dstar //= g
            g = math.gcd(Dstar, g)
        for i in range(R):
            stats['cuts'] += 1
            stats['rel'].append(math.log(abs(V[i])) - math.log(D) if V[i] else float('nan'))
            if Dstar > 1:
                stats['share'].append(math.log(math.gcd(Dstar, V[i])) / math.log(Dstar))
            for p, k in good.items():
                stats['prime_cuts'] += 1
                stats['exp_hit'] += 1 / p
                stats['exp_hi'] += 1 / p ** (k + 1)
                if V[i] % p == 0:
                    stats['hit'] += 1
                    if V[i] % p ** (k + 1) == 0:
                        stats['hi'] += 1
                if all(V[(i + d) % R] % p == 0 for d in range(3)):
                    stats['triple'] += 1
    rel = [r for r in stats['rel'] if r == r]
    sh = stats['share']
    print(f"\n== {label}: {len(cycles)} 个循环，{stats['cuts']} 个奇数切口 ==")
    print(f"三切口恒等式: {'全部成立' if stats['idok'] else '有失败'}")
    print(f"(p, 切口) 对数 {stats['prime_cuts']}: p|V_i 实测 {stats['hit']}，随机期望 {stats['exp_hit']:.1f}")
    print(f"  p^(v_p(D)+1) | V_i 实测 {stats['hi']}，随机期望 {stats['exp_hi']:.2f}")
    print(f"  连续三个切口同时 p|V: {stats['triple']}（式 (2) 断言 0）")
    print(f"log|V_i| - log D: 平均 {sum(rel)/len(rel):.2f}，最小 {min(rel):.2f}，最大 {max(rel):.2f}")
    if sh:
        print(f"log gcd(D*,V_i)/log D*: 平均 {sum(sh)/len(sh):.4f}，最大 {max(sh):.3f}，"
              f"=1 的切口 {sum(s > 0.999 for s in sh)} / {len(sh)}")


def main():
    random.seed(11)
    small = []
    for q in range(1, 600, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 10000):
            if math.gcd(math.gcd(*cyc), q) == 1 and sum(v & 1 for v in cyc) >= 5:
                small.append((q, cyc))
    study("小 q 整数循环（q<600）", small)

    lifts = []
    alpha = math.log2(3)
    for S in range(30, 71, 4):
        R = int(S / alpha)
        got = 0
        while got < 3:
            pos = sorted(random.sample(range(S), R))
            word = [1 if i in pos else 0 for i in range(S)]
            if not primitive_word(word):
                continue
            res = lift(word)
            if res and math.gcd(math.gcd(*res[1]), res[0]) == 1:
                lifts.append(res)
                got += 1
    study("有理循环提升（S=30..70）", lifts)


if __name__ == "__main__":
    main()
