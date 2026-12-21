"""G11.md 的复核。`python -B g11_check.py`。

A. G | Res(F, 2X^b-3)，比 G9-ABC 命题 A.1 的 rad(G) | Res 强。
B. Mahler 测度界 ln|Res| <= d·ln5 + b·ln M(f)，以及它在真实 F 上比 d·ln3 + b·ln T 省多少。
C. G11 的门槛表与计数障碍。
"""
import math
from math import gcd

import numpy as np
from sympy import Poly, symbols

from g9abc_check import c_of, classes, gap_set, rad, theta_mod

X = symbols("X")
SMAX = 18


def mahler(coeff):
    """coeff 是 {次数: 系数}。M(f) = |a_d| * prod max(1, |root|)。"""
    d = max(coeff)
    co = [coeff.get(i, 0) for i in range(d + 1)]
    if d == 0:
        return abs(co[0])
    r = np.polynomial.polynomial.Polynomial(co).roots()
    return abs(co[-1]) * float(np.prod(np.maximum(1.0, np.abs(r))))


def F_of(w, S, R):
    """半模多项式 F = 1 + (X-1) sum_{j in E} X^j，E 为该串的缺口子集。"""
    co = {0: 1}
    for j in set(gap_set(w, S, R)):
        co[j + 1] = co.get(j + 1, 0) + 1
        co[j] = co.get(j, 0) - 1
    return {k: v for k, v in co.items() if v}


def partA_B():
    n = okG = okRad = okM = 0
    oldhit = newhit = 0
    gains = []
    for S in range(6, SMAX + 1):
        for R in range(S // 2 + 1, S):
            if 3**R >= 2**S or gcd(S, R) != 1:
                continue
            b, D = S - R, 2**S - 3**R
            th = theta_mod(S, R, D)
            assert pow(th, R, D) == 2 % D and pow(th, S, D) == 3 % D
            g2 = Poly(2 * X**b - 3, X)
            for w in classes(S, R):
                n += 1
                G = gcd(D, c_of(w, R))
                co = F_of(w, S, R)
                d, T = max(co), len(co)
                H = max(abs(v) for v in co.values())
                res = int(Poly(sum(v * X**k for k, v in co.items()), X).resultant(g2))
                assert res != 0
                okRad += res % rad(G) == 0
                okG += res % G == 0
                M = mahler(co)
                new = d * math.log(5) + b * math.log(M)
                old = d * math.log(3) + b * math.log(T * H)
                okM += math.log(abs(res)) <= new + 1e-7
                gains.append(old - new)
                oldhit += old < S * math.log(2)
                newhit += min(old, new) < S * math.log(2)
    print(f"[A] S<={SMAX}、gcd(S,R)=1 的 {n} 个旋转类：")
    print(f"    rad(G) | Res 成立 {okRad} 个；G | Res 成立 {okG} 个"
          f"{'（全部）' if okG == n else '（有失败）'}")
    print(f"[B] Mahler 界 ln|Res| <= d·ln5 + b·ln M(f) 成立 {okM} 个"
          f"{'（全部）' if okM == n else '（有失败）'}；"
          f"比 d·ln3 + b·ln(T·H) 平均省 {sum(gains) / len(gains):.2f} 自然对数")
    print(f"    证书门槛 < S·ln2：旧界 {oldhit} 个，取两者较小值 {newhit} 个")


def partC():
    bS = 1 - 1 / math.log2(3)
    print(f"[C] b/S = 1 - 1/log2(3) = {bS:.4f}。需要 deg f·ln5 + b·ln M(f) < S·ln2。")
    print(f"    {'deg f / S':>10} {'ln M(f) <':>11} {'M(f) <':>9}  与 Lehmer 下界 1.17628 比较")
    for dS in [0.0, 0.1, 0.2, 0.3, bS]:
        lnM = (math.log(2) - dS * math.log(5)) / bS
        print(f"    {dS:10.4f} {lnM:11.3f} {math.exp(lnM):9.3f}  "
              f"{'仍有空间' if math.exp(lnM) > 1.17628 else '低于下界，不可能'}")
    xs = np.arange(0.0, bS, 0.0005)
    vals = xs * (math.log(2) - xs * math.log(5)) / bS
    i = int(np.argmax(vals))
    print(f"    计数：次数 <= d、M <= B 的整系数多项式约 B^d 个。要在 G = D = 2^S 处撞上，")
    print(f"    需 d·ln B >= S·ln2，其中 ln B = (S·ln2 - d·ln5)/b。")
    print(f"    max_d (d·ln B)/S = {vals[i]:.4f}（在 deg f/S = {xs[i]:.3f} 处），"
          f"需要 >= ln2 = {math.log(2):.4f}，差 {math.log(2) / vals[i]:.2f} 倍。")


if __name__ == "__main__":
    partA_B()
    print()
    partC()
