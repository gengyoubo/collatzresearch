"""MultiPeak 的 2-进 / 3-进关系对有理循环是否自动成立（README 第 25 节）。

每个奇偶串 w（长 S、R 个 1）给出有理循环 x_i = c_i / D，D = 2^S − 3^R 与 6 互素，
所以所有 x_i 都是 2-进和 3-进整数。把循环按峰（a 个奇数步 + b 个偶数步）切开，
对有理的峰底 n_i 检查 MultiPeak.lean 的各条关系：
  3a  v2(n_i + 1) = a_i；
  3c  3^{a_i} u_i − 1 = 2^{b_i}(2^{a_{i+1}} u_{i+1} − 1)，u_i = (n_i + 1)/2^{a_i}；
  3d.1  3 | u_{i+1} ⇔ 2 | b_i（3-进意义）；
  3d.2  v3(u_{i+1}) = v3(3^{a_i} u_i + 2^{b_i} − 1)；
  3d.4b min v3(u_i) = min v3(2^{b_i} − 1)。
再统计只对整数循环成立的"大小"推论：进位界 n_i + 1 ≥ 2^{a_i}（等价于 u_i ≥ 1），
以及 3-进加强 u_i ≥ 3^{v3(u_i)}，在多少串的有理循环上失败（失败 = 整数性在起作用）。
运行：python multipeak_rational.py
"""
import random
from fractions import Fraction
from math import log


def vp(x: Fraction, p: int) -> int:
    if x == 0:
        return 10 ** 9
    v, a, b = 0, x.numerator, x.denominator
    while a % p == 0:
        a //= p; v += 1
    while b % p == 0:
        b //= p; v -= 1
    return v


def peaks(w, S, R):
    D = 2 ** S - 3 ** R
    c = 0
    for i in range(S):
        if w[i]:
            c = 3 * c + 2 ** i
    xs = []
    for i in range(S):
        xs.append(Fraction(c, D))
        c = (3 * c + D) // 2 if w[i] else c // 2
    # rotate so position 0 starts a peak (w[0]=1, w[-1]=0)
    st = next(i for i in range(S) if w[i] and not w[i - 1])
    w = w[st:] + w[:st]; xs = xs[st:] + xs[:st]
    res, i = [], 0
    while i < S:
        a = 0
        while i + a < S and w[i + a]:
            a += 1
        b = 0
        while i + a + b < S and not w[i + a + b]:
            b += 1
        res.append((xs[i], a, b))
        i += a + b
    return res


def check(w, S, R):
    P = peaks(w, S, R)
    m = len(P)
    ok = True
    us = [(n + 1) / 2 ** a for n, a, b in P]
    for i, (n, a, b) in enumerate(P):
        j = (i + 1) % m
        ok &= vp(n + 1, 2) == a
        ok &= 3 ** a * us[i] - 1 == 2 ** b * (2 ** P[j][1] * us[j] - 1)
        ok &= (vp(us[j], 3) >= 1) == (b % 2 == 0)
        ok &= vp(us[j], 3) == vp(3 ** a * us[i] + 2 ** b - 1, 3)
    ok &= min(vp(u, 3) for u in us) == min(vp(Fraction(2 ** b - 1), 3) for _, _, b in P)
    carry_fail = any(u < 1 for u in us)
    v3_fail = any(u < 3 ** vp(u, 3) for u in us)
    all_b_odd = all(b % 2 == 1 for _, _, b in P)
    return ok, carry_fail, v3_fail, all_b_odd


rng = random.Random(7)
alpha = log(3) / log(2)
print("S    R   串数  2/3-进关系全成立  进位界失败  3-进加强失败  所有 b 为奇数")
for S in (20, 30, 41, 53, 65, 84, 106):
    R = int(S / alpha)
    if 3 ** R >= 2 ** S:
        R -= 1
    tot = good = cf = vf = odd = 0
    for _ in range(2000):
        pos = rng.sample(range(S), R)
        w = [0] * S
        for p in pos:
            w[p] = 1
        ok, c1, c2, ob = check(w, S, R)
        tot += 1; good += ok; cf += c1; vf += c2; odd += ob
    print(f"{S:3} {R:3} {tot:5}  {good:6}           {cf / tot:.3f}       {vf / tot:.3f}        {odd / tot:.4f}")



def size_filters(w, S, R):
    """只用整数：u_i < 1 ⇔ c_i + D < 2^a·D；v3(u_i) = v3(c_i + D)（D、2 是 3-进单位）。"""
    D = 2 ** S - 3 ** R
    c = 0
    for i in range(S):
        if w[i]:
            c = 3 * c + (1 << i)
    cs = []
    for i in range(S):
        cs.append(c)
        c = (3 * c + D) >> 1 if w[i] else c >> 1
    carry = v3f = False
    for i in range(S):
        if w[i] and not w[i - 1]:
            a = 0
            while w[(i + a) % S]:
                a += 1
            num = cs[i] + D            # = (n_i + 1)·D
            if num < (D << a):
                carry = True
            k, t = 0, num
            while t % 3 == 0:
                t //= 3; k += 1
            if num < (D << a) * 3 ** k:
                v3f = True
    return carry, v3f


# 第二部分：Λ 越小，两个"大小"过滤器还剩多少作用（取 log2 3 的上渐近分数）
print()
print("S      R      Λ          串数  进位界失败  3-进加强失败  仅 3-进失败  log2(1/Λ)")
for S, R, n in ((65, 41, 2000), (485, 306, 1000), (24727, 15601, 40)):
    lam = S * log(2) - R * log(3)
    cf = vf = only3 = 0
    for _ in range(n):
        pos = rng.sample(range(S), R)
        w = [0] * S
        for p in pos:
            w[p] = 1
        c1, c2 = size_filters(w, S, R)
        cf += c1; vf += c2; only3 += (c2 and not c1)
    print(f"{S:6} {R:6} {lam:.3e}  {n:4}  {cf / n:.3f}       {vf / n:.3f}        {only3 / n:.3f}      {log(1 / lam, 2):.1f}")
