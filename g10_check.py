"""G10（循环最小元的超多项式下界）的数值核对（G10.md）。

1. 两侧公式：最小元 m（3x+q 中为 m/q）满足
     1/(3(e^Delta-1) pi_max) <= m < 1/(3 eta pi_max)，即 rho = 3 Delta pi_max m ∈ [Delta/(e^Delta-1), Delta/eta)。
   在 3x+q 循环与随机串的有理循环（m = min c_i / D）上核对。
2. 有理循环反例：随机串（R = floor(S/log2 3)）的有理最小元 min c_i/D 不随 R 多项式增长，
   说明 G10 的任何证明必须用整数性 D | c。
3. 启发式：(S,R) 处的期望循环数 E = C(S,R)/(S D)；沿 log2 3 的渐近分数列出 log2 E。
运行：python -B g10_check.py
"""
import math
import random

import mpmath as mp

from g3_negation_check import cycles_3xq


def odd_profile(w):
    """返回 (S, R, Delta, eta, pi 列表, 各奇数位旋转分子 c_i)。"""
    S, R = len(w), sum(w)
    pos = [t for t in range(S) if w[t]]
    mm = [R * s - S * i for i, s in enumerate(pos)]
    M = max(mm)
    wt = [2.0 ** ((v - M) / R) for v in mm]
    tot = sum(wt)
    pi = [v / tot for v in wt]
    cs = []
    for t in pos:
        u = w[t:] + w[:t]
        c, j = 0, 0
        for k, b in enumerate(u):
            if b:
                c += 2 ** k * 3 ** (R - 1 - j)
                j += 1
        cs.append(c)
    Delta = S * math.log(2) - R * math.log(3)
    return S, R, Delta, -math.expm1(-Delta), pi, cs


def part1():
    lo_ok = hi_ok = 0
    tot = 0
    rhos = []
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            w = [v & 1 for v in cyc]
            S, R, Delta, eta, pi, cs = odd_profile(w)
            if Delta <= 0:
                continue
            m = min(cyc[t] for t in range(S) if w[t]) / q
            rho = 3 * Delta * max(pi) * m
            tot += 1
            lo_ok += rho >= Delta / math.expm1(Delta) * (1 - 1e-12)
            hi_ok += rho < Delta / eta * (1 + 1e-12)
            rhos.append(rho)
    print(f"1. 3x+q 循环 {tot} 个：下界成立 {lo_ok}，上界成立 {hi_ok}；rho = 3 Delta pi_max m 范围 "
          f"[{min(rhos):.4f}, {max(rhos):.4f}]")
    rng = random.Random(7)
    bad = 0
    rows = []
    for S in (20, 40, 80, 160, 320, 640):
        R = int(S / math.log2(3))
        vals = []
        for _ in range(40):
            pos = set(rng.sample(range(S), R))
            w = [1 if t in pos else 0 for t in range(S)]
            S_, R_, Delta, eta, pi, cs = odd_profile(w)
            D = 2 ** S - 3 ** R
            mr = min(cs) / D
            rho = 3 * Delta * max(pi) * mr
            if not (Delta / math.expm1(Delta) * (1 - 1e-9) <= rho < Delta / eta * (1 + 1e-9)):
                bad += 1
            vals.append(mr)
        vals.sort()
        rows.append((S, R, Delta, vals[len(vals) // 2], vals[-1]))
    print(f"   随机串有理循环 240 个：两侧公式{'全部成立' if bad == 0 else f'失败 {bad}'}")
    print("2. 有理循环的最小元 min c_i/D（每个 S 取 40 个随机串，R = floor(S/log2 3)）：")
    for S, R, Delta, med, mx in rows:
        print(f"   S={S:4d} R={R:4d} Delta={Delta:.3f}  中位数 {med:.3g}  最大 {mx:.3g}")


def part3():
    mp.mp.dps = 60
    a = mp.log(3, 2)
    h = -(1 / a) * mp.log(1 / a, 2) - (1 - 1 / a) * mp.log(1 - 1 / a, 2)
    print(f"3. 启发式：log2 E ≈ log2 C(S,R) - log2 S - log2 D，h = {mp.nstr(h, 8)}，1 - h = {mp.nstr(1 - h, 6)}")
    # 上渐近分数 p/q > log2 3（D > 0）
    x = a
    p0, q0, p1, q1 = 1, 0, int(mp.floor(x)), 1
    x = 1 / (x - mp.floor(x))
    out = []
    for _ in range(40):
        an = int(mp.floor(x))
        p0, q0, p1, q1 = p1, q1, an * p1 + p0, an * q1 + q0
        x = 1 / (x - an)
        if mp.mpf(p1) / q1 > a and q1 >= 5:
            out.append((p1, q1))
        if q1 > 10 ** 15:
            break
    for S, R in out:
        Delta = S * mp.log(2) - R * mp.log(3)
        eta = -mp.expm1(-Delta)
        lgC = (mp.loggamma(S + 1) - mp.loggamma(R + 1) - mp.loggamma(S - R + 1)) / mp.log(2)
        lgE = lgC - mp.log(S, 2) - S - mp.log(eta, 2)
        print(f"   S={S:<18d} R={R:<18d} Delta={mp.nstr(Delta, 4):>10}  1/(3Delta)≈2^{mp.nstr(mp.log(1/(3*Delta), 2), 4):>6}"
              f"  log2 E = {mp.nstr(lgE, 6)}")


if __name__ == "__main__":
    part1()
    part3()
