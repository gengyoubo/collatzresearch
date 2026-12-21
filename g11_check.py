"""G11.md 的复核。`python -B g11_check.py [部分...]`，部分取 A C D E F G H I J K L，缺省全跑。
各部分互不依赖，可分开并行运行。

A. G | Res(F, 2X^b-3)（强于 G9-ABC 命题 A.1）与 Mahler 界（命题 2），S <= 18 全部旋转类。
C. 代价版的门槛表与计数障碍。
D. 恒等式 |Res(3X^{2R-S} - 4, 2X^{S-R} - 3)| = D。
E. 代价版 G11 的四个反例：按 Mahler 盒子穷举，证明没有 f 达到门槛。
F. 精确版 G11' 在这四个串上的证书：f(theta) ≡ 0 (mod G) 且 0 < |Res| < D。
G. 3x+5 的两个长 27 的圈（D/G = 5）：Dedekind 判别、5 上方素理想 p 的 p^5 与 p·p'，
   以及 L_G 盒子（||f||_inf <= 5）中 |Res| 的最小值（等于 D，即盒内无证书）。
H. A = Z[1/2][beta]（beta^10 = 3/2）中 ||f||_inf <= 2 的全部 f：奇部范数为 5 的个数
   （对照 2045 = 5·409 与 3125 = 5^5）。
I. 命题 4'：P_D = (beta^R - 2)（R < S/2）或 (3beta^(2R-S) - 4)（R >= S/2）；
   1-圈 1^R 0^b 的 c ≡ 2^R(2^b - 1) (mod D) 与 0 < 2^b - 1 < D。
J. 构造性版本（第 8.3 节）：S <= 18 全部旋转类上，半模多项式 F、带余除法（u = 1 与最佳旋转）、
   盒内最优（u = 1、旋转、任意 u）的 ln|Res| 与 ln D 比较。
K. (27,17) 的两个 3x+5 串在 Q(2^(1/17)) 与 Q(3^(1/27)) 中的证书（5 上方素理想是主理想）。
L. 带余除法随 b 增大的表现：S = 20..36，每对 (S,R) 随机 60 个串。
"""
import math
import random
import sys
from itertools import product
from math import comb, gcd

import numpy as np
from sympy import Poly, cyclotomic_poly, symbols, totient

from g9abc_check import c_of, classes, gap_set, rad, theta_mod

X = symbols("X")
SMAX = 18
LN5 = math.log(5)


def mahler_list(co):
    """co 低次在前（可含首尾零）。M(f) = |a_d| * prod max(1, |root|)。"""
    co = list(co)
    while co[-1] == 0:
        co.pop()
    k = 0
    while co[k] == 0:
        k += 1
    co = co[k:]
    if len(co) == 1:
        return float(abs(co[0]))
    r = np.polynomial.polynomial.Polynomial(co).roots()
    return abs(co[-1]) * float(np.prod(np.maximum(1.0, np.abs(r))))


def mahler(coeff):
    d = max(coeff)
    return mahler_list([coeff.get(i, 0) for i in range(d + 1)])


def res2(co, b):
    """Res(f, 2X^b - 3)，co 低次在前。"""
    f = Poly(sum(c * X**i for i, c in enumerate(co)), X)
    return int(f.resultant(Poly(2 * X**b - 3, X)))


def F_of(w, S, R):
    """半模多项式 F = 1 + (X-1) sum_{j in E} X^j，E 为该串的缺口子集。"""
    co = {0: 1}
    for j in set(gap_set(w, S, R)):
        co[j + 1] = co.get(j + 1, 0) + 1
        co[j] = co.get(j, 0) - 1
    return {k: v for k, v in co.items() if v}


# ---------------------------------------------------------------- A
def part_A():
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
                new = d * LN5 + b * math.log(M)
                old = d * math.log(3) + b * math.log(T * H)
                okM += math.log(abs(res)) <= new + 1e-7
                gains.append(old - new)
                oldhit += old < S * math.log(2)
                newhit += min(old, new) < S * math.log(2)
    print(f"[A] S<={SMAX}、gcd(S,R)=1 的 {n} 个旋转类：")
    print(f"    rad(G) | Res 成立 {okRad} 个；G | Res 成立 {okG} 个"
          f"{'（全部）' if okG == n else '（有失败）'}")
    print(f"    Mahler 界 ln|Res| <= d·ln5 + b·ln M(f) 成立 {okM} 个"
          f"{'（全部）' if okM == n else '（有失败）'}；"
          f"比 d·ln3 + b·ln(T·H) 平均省 {sum(gains) / len(gains):.2f} 自然对数")
    print(f"    证书门槛 < S·ln2：旧界 {oldhit} 个，取两者较小值 {newhit} 个")


# ---------------------------------------------------------------- C
def part_C():
    bS = 1 - 1 / math.log2(3)
    print(f"[C] b/S = 1 - 1/log2(3) = {bS:.4f}。代价版需要 deg f·ln5 + b·ln M(f) < S·ln2。")
    print(f"    {'deg f / S':>10} {'ln M(f) <':>11} {'M(f) <':>9}  与 Lehmer 下界 1.17628 比较")
    for dS in [0.0, 0.1, 0.2, 0.3, bS]:
        lnM = (math.log(2) - dS * LN5) / bS
        print(f"    {dS:10.4f} {lnM:11.3f} {math.exp(lnM):9.3f}  "
              f"{'仍有空间' if math.exp(lnM) > 1.17628 else '低于下界，不可能'}")
    xs = np.arange(0.0, bS, 0.0005)
    vals = xs * (math.log(2) - xs * LN5) / bS
    i = int(np.argmax(vals))
    print(f"    计数：max_d (d·ln B)/S = {vals[i]:.4f}（deg f/S = {xs[i]:.3f}），"
          f"需要 >= ln2 = {math.log(2):.4f}，差 {math.log(2) / vals[i]:.2f} 倍。")


# ---------------------------------------------------------------- D
def part_D():
    ok = n = 0
    for S in range(5, 60):
        for R in range(S // 2 + 1, (2 * S + 2) // 3):
            if gcd(S, R) != 1 or 3**R >= 2**S or not (0 < 2 * R - S < S - R):
                continue
            n += 1
            i, b = 2 * R - S, S - R
            D = 2**S - 3**R
            th = theta_mod(S, R, D)
            ok += (abs(res2([-4] + [0] * (i - 1) + [3], b)) == D) and (3 * pow(th, i, D) - 4) % D == 0
    print(f"[D] |Res(3X^(2R-S) - 4, 2X^(S-R) - 3)| = D 且 3·theta^(2R-S) ≡ 4 (mod D)："
          f"检验 {n} 对 (S,R)（5<=S<60），成立 {ok} 对{'（全部）' if ok == n else '（有失败）'}")
    print("    由此 P_D = (3·beta^(2R-S) - 4)（命题 4：同在 P_D 中且指数都是 D）")
    ok = n = 0
    for S in range(5, 60):
        for R in range(1, S):
            if gcd(S, R) != 1 or 3**R >= 2**S:
                continue
            D = 2**S - 3**R
            u, v = egcd_uv(S, R)
            lead, const = 3**max(-u, 0) * 2**max(-v, 0), 3**max(u, 0) * 2**max(v, 0)
            n += 1
            ok += (lead * theta_mod(S, R, D) - const) % D == 0
    print(f"    一次多项式 g1 = 3^max(-u,0)·2^max(-v,0)·X - 3^max(u,0)·2^max(v,0) 在 theta 处模 D 为零："
          f"{ok}/{n} 对 (S,R)（7.5 节：g 可自由选时取 f = G 即得 |Res| = G）")


def egcd_uv(S, R):
    """返回 (u, v) 使 uS + vR = 1。"""
    def ext(a, b):
        if b == 0:
            return a, 1, 0
        g, x, y = ext(b, a % b)
        return g, y, x - (a // b) * y
    g, u, v = ext(S, R)
    assert g == 1
    return u, v


# ---------------------------------------------------------------- E, F
# 四个 D/G 较小的串：(串, 精确证书 f（低次在前）)
CASES = [
    ("11101000100", [-4, 3, 2, -3, 2, 1]),
    ("11101011011001000", [5, 5, -5, -3, 6, 2, -3, -2]),
    ("11000100000", [-1, 0, 3, -2, 3, 0, -1, 3]),
    ("110100100110001000", [-1, 0, -2, 1, -2, 0, -2, 1, 1, 2, 1]),
]


def word_data(bits):
    S, R = len(bits), bits.count("1")
    D = 2**S - 3**R
    c, f = 0, 0
    for k, ch in enumerate(bits):
        if ch == "1":
            c += 3 ** (R - 1 - f) << k
            f += 1
    G = gcd(c, D)
    th = theta_mod(S, R, D)
    assert pow(th, R, D) == 2 % D and pow(th, S, D) == 3 % D
    return S, R, S - R, D, G, th % G


def m_min(d):
    """次数 <= d 的非分圆不可约整系数多项式（除 ±X）的最小 Mahler 测度的下界。
    d<=7：Smyth（非互反者 >= 1.3247），互反者次数为偶，次数 2/4/6 最小为 2.618/1.7221/1.4012。
    d=8,9：1.2806（8 次最小 Salem 数）。d>=10：Lehmer 数 1.17628（次数 <= 54 已证最小）。"""
    return 1.3247 if d <= 7 else 1.2806 if d <= 9 else 1.17628


def mitm(ranges, pw, G):
    h = len(ranges) // 2
    tab = {}
    for lo in product(*ranges[:h]):
        tab.setdefault(sum(c * pw[i] for i, c in enumerate(lo)) % G, []).append(lo)
    out = []
    for hi in product(*ranges[h:]):
        r = (-sum(c * pw[h + i] for i, c in enumerate(hi))) % G
        out.extend(lo + hi for lo in tab.get(r, ()))
    return out


def cyclo_products(maxdeg):
    ds = [d for d in range(1, 8 * maxdeg + 3) if int(totient(d)) <= maxdeg]
    P = {d: [int(c) for c in reversed(Poly(cyclotomic_poly(d, X), X).all_coeffs())] for d in ds}
    out = []

    def mul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        return r

    def rec(k0, cur):
        out.append(cur)
        for k in range(k0, len(ds)):
            p = P[ds[k]]
            if len(cur) + len(p) - 2 <= maxdeg:
                rec(k, mul(cur, p))
    rec(0, [1])
    return out


def part_E():
    print("[E] 代价版 G11 的反例：穷举一切可能满足 deg f·ln5 + b·ln M(f) < ln D 的 f")
    print("    （盒子由 Mahler 系数界 |a_i| <= C(d,i)·M 给出；M 低于 m(d) 的次数只剩分圆积）")
    for bits, _ in CASES:
        S, R, b, D, G, th = word_data(bits)
        lnD = math.log(D)
        pw = [pow(th, i, G) for i in range(b)]
        reach = []
        dmax_c = min(b - 1, int(lnD / LN5 - 1e-12))
        cyc = [p for p in cyclo_products(dmax_c) if sum(c * pw[i] for i, c in enumerate(p)) % G == 0]
        reach += [(len(p) - 1) * LN5 for p in cyc]
        total = 0
        boxes = []
        for d in range(b):
            B = math.exp((lnD - d * LN5) / b)
            if B < 1:
                break
            if B < m_min(d):
                boxes.append(f"d={d}:分圆")
                continue
            ranges = []
            for i in range(d + 1):
                h = int(math.floor(comb(d, i) * B + 1e-12))
                rg = list(range(-h, h + 1))
                ranges.append([v for v in rg if v] if i == d else rg)
            total += math.prod(len(r) for r in ranges)
            for f in mitm(ranges, pw, G):
                reach.append(d * LN5 + b * math.log(mahler_list(f)))
            boxes.append(f"d={d}:盒")
        good = [x for x in reach if x < lnD]
        print(f"    {bits}  (S,R)=({S},{R}) D={D} G={G} D/G={D // G}：盒内 {total} 个候选，"
              f"分圆积命中 {len(cyc)}；代价 < ln D={lnD:.2f} 的 f：{len(good)} 个"
              f"{' → 代价版不成立' if not good else ''}")


def part_F():
    print("[F] 精确版 G11' 的证书：f(theta) ≡ 0 (mod G)，deg f < b，0 < |Res(f, 2X^b-3)| < D")
    for bits, f in CASES:
        S, R, b, D, G, th = word_data(bits)
        assert len(f) <= b
        z = sum(c * pow(th, i, G) for i, c in enumerate(f)) % G
        r = abs(res2(f, b))
        cost = (len(f) - 1) * LN5 + b * math.log(mahler_list(f))
        print(f"    {bits}：f(theta) mod G = {z}，|Res| = {r} = {r // G}·G = {r / D:.3f}·D "
              f"{'< D ✓' if 0 < r < D and r % G == 0 and z == 0 else '✗'}；"
              f"该 f 的代价 {cost:.2f} vs ln D {math.log(D):.2f}")


def cycle_word(x0, q):
    """3x+q 的整圈（捷径映射）从 x0 出发的奇偶串。"""
    bits, x = [], x0
    while True:
        bits.append(x & 1)
        x = (3 * x + q) // 2 if x & 1 else x // 2
        if x == x0:
            return "".join(map(str, bits))


def part_G():
    from fractions import Fraction
    S, R, q = 27, 17, 5
    b, D = S - R, 2**S - 3**R
    print(f"[G] 3x+5 的长 27 的圈：(S,R)=({S},{R})，b={b}，D={D} = 5·71·14303")
    for x0 in (187, 347):
        w = cycle_word(x0, q)
        S1, R1, b1, D1, G, th = word_data(w)
        print(f"    最小元 {x0}：串 {w}，G = {G} = D/{D1 // G}")
    # Dedekind 判别：X^10 - 3/2 ≡ (X^2-4)^5 (mod 5)，余项 (X^10 - 3/2 - (X^2-4)^5)/5 在 X=±2 处的值
    val = (Fraction(2)**10 - Fraction(3, 2)) / 5
    r5 = val.numerator * pow(val.denominator, -1, 5) % 5
    print(f"    Dedekind 判别：余项在 ±2 处 = {val} ≡ {r5} (mod 5) "
          f"{'≠ 0，A 在 5 处正则，5A = p^5·p\'^5，p = (5, β-2)' if r5 else '= 0'}")
    th = theta_mod(S, R, D)
    print(f"    theta mod 5 = {th % 5}，故 D/G = 5 那一部分正是 p")
    for name, co in (("β^5 - 2", [-2, 0, 0, 0, 0, 1]), ("β^2 + 1", [1, 0, 1])):
        r = abs(res2(co, b))
        in_p = sum(c * 2**i for i, c in enumerate(co)) % 5 == 0
        in_pp = sum(c * (-2)**i for i, c in enumerate(co)) % 5 == 0
        print(f"    |Res({name}, 2X^10 - 3)| = {r}；在 p 中：{in_p}，在 p' 中：{in_pp}")
    print("    → (β^5 - 2) = p^5、(β^2 + 1) = p·p'：p 的类阶为 1 或 5")
    G = D // q
    th = th % G
    pw = [pow(th, i, G) for i in range(b)]
    H = 5
    F = mitm([list(range(-H, H + 1))] * b, pw, G)
    F = np.array([f for f in F if any(f)], dtype=float)
    beta = 1.5 ** (1 / b) * np.exp(2j * np.pi * np.arange(b) / b)
    V = beta[None, :] ** np.arange(b)[:, None]
    deg = np.array([max(i for i in range(b) if row[i]) for row in F])
    with np.errstate(divide="ignore"):
        lr = deg * math.log(2) + np.log(np.abs(F @ V)).sum(axis=1)
    best = min((abs(res2([int(v) for v in F[k]], b)), k) for k in np.argsort(lr)[:200])
    print(f"    L_G 盒子 ||f||_inf <= {H}：{len(F)} 个向量，最小 |Res| = {best[0]} = {best[0] / D:.3f}·D，"
          f"f = {[int(v) for v in F[best[1]]]}{'（盒内无证书）' if best[0] >= D else ''}")


def part_H():
    b = 10
    beta = 1.5 ** (1 / b) * np.exp(2j * np.pi * np.arange(b) / b)
    V = beta[None, :] ** np.arange(b)[:, None]
    rng = range(-2, 3)
    blk = np.array(list(product(rng, repeat=5)), dtype=float)
    IV, OV = blk @ V[:5], blk @ V[5:]
    dlo = np.array([max([i for i in range(5) if r[i]] or [-1]) for r in blk])
    dhi = np.array([max([5 + i for i in range(5) if r[i]] or [-1]) for r in blk])
    targets = {5: [], 2045: [], 3125: []}
    for o in range(len(blk)):
        d = np.maximum(dlo, dhi[o])
        with np.errstate(divide="ignore"):
            lr = d * math.log(2) + np.log(np.abs(IV + OV[o])).sum(axis=1)
        for t, lst in targets.items():
            with np.errstate(invalid="ignore"):
                u = (lr - math.log(t)) / math.log(2)
                k = np.where((d >= 0) & np.isfinite(u) & (np.abs(u - np.round(u)) < 1e-6)
                             & (u > -0.5) & (u < 60))[0]
            lst.extend((tuple(int(v) for v in blk[j]) + tuple(int(v) for v in blk[o])) for j in k)
    print(f"[H] A = Z[1/2][β]（β^10 = 3/2）中 deg < 10、||f||_inf <= 2 的全部 {len(blk) ** 2} 个 f：")
    for t, lst in targets.items():
        conf = 0
        for f in lst[:30]:
            r = abs(res2(list(f), b))
            while r and r % 2 == 0:
                r //= 2
            conf += r == t
        print(f"    奇部范数 = {t}：浮点筛出 {len(lst)} 个，前 {min(30, len(lst))} 个中精确核对 {conf} 个")

# ---------------------------------------------------------------- I, J, K, L（第 8 节）
LOG2 = math.log(2)


def conj_b(b):
    """2X^b - 3 的 b 个复根 (3/2)^(1/b)·e^(2πik/b)。"""
    r = 1.5 ** (1.0 / b)
    return np.array([r * np.exp(2j * np.pi * k / b) for k in range(b)])


def lnres_vec(f, betas):
    """ln|Res(f, 2X^b-3)| = deg f·ln2 + sum_k ln|f(beta_k)|；f 为系数列表，低次在前。"""
    d = max(i for i, v in enumerate(f) if v)
    vals = np.polyval(np.array(f[::-1], dtype=float), betas)
    return d * LOG2 + float(np.sum(np.log(np.abs(vals))))


def lnres_dict(co, betas):
    vals = sum(v * betas ** k for k, v in co.items())
    return max(co) * LOG2 + float(np.sum(np.log(np.abs(vals))))


def _ip(u, v, w2):
    return sum(a * c * z for a, c, z in zip(u, v, w2))


def _gso(B, w2):
    n = len(B)
    Bs, mu = [], [[0.0] * n for _ in range(n)]
    for i in range(n):
        v = [float(x) for x in B[i]]
        for j in range(i):
            mu[i][j] = _ip(B[i], Bs[j], w2) / _ip(Bs[j], Bs[j], w2)
            v = [a - mu[i][j] * c for a, c in zip(v, Bs[j])]
        Bs.append(v)
    return Bs, mu


def lll_w(B, w2, delta=0.99):
    """加权内积 sum u_i v_i w2_i 下的 LLL；w2_i = |beta|^(2i) 时就是 Minkowski 嵌入的度量。"""
    B = [list(v) for v in B]
    k = 1
    Bs, mu = _gso(B, w2)
    while k < len(B):
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q * c for a, c in zip(B[k], B[j])]
                Bs, mu = _gso(B, w2)
        if _ip(Bs[k], Bs[k], w2) >= (delta - mu[k][k - 1] ** 2) * _ip(Bs[k - 1], Bs[k - 1], w2):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu = _gso(B, w2)
            k = max(k - 1, 1)
    return B, Bs


def LD_setup(S, R):
    """L_D = {f : deg f < b, f(theta) ≡ 0 (mod D)} 的约化基，只依赖 (S,R)。"""
    b, D = S - R, 2**S - 3**R
    th = theta_mod(S, R, D)
    thp = [pow(th, i, D) for i in range(b)]
    betas = conj_b(b)
    w2 = [abs(betas[0]) ** (2 * i) for i in range(b)]
    basis = [[D] + [0] * (b - 1)] + [[(-thp[i]) % D if j == 0 else int(j == i) for j in range(b)]
                                       for i in range(1, b)]
    RB, RBs = lll_w(basis, w2)
    return b, D, thp, betas, w2, RB, RBs


def divide_c(RB, RBs, w2, x):
    """带余除法：常数 x 经 Babai 最近平面约化到 L_D 的基本区域，返回余数 f（f(theta) ≡ x）。"""
    v = [x] + [0] * (len(RB) - 1)
    for i in range(len(RB) - 1, -1, -1):
        q = round(_ip(v, RBs[i], w2) / _ip(RBs[i], RBs[i], w2))
        if q:
            v = [a - q * y for a, y in zip(v, RB[i])]
    return v


def part_I():
    n = ok = k1 = 0
    for S in range(2, 60):
        for R in range(1, S):
            if gcd(S, R) != 1 or 3**R >= 2**S:
                continue
            b, D = S - R, 2**S - 3**R
            th = theta_mod(S, R, D) if D > 1 else 0
            if R < b:
                p, z = X**R - 2, (pow(th, R, D) - 2) % D == 0
            else:
                p, z = 3 * X**(2 * R - S) - 4, (3 * pow(th, 2 * R - S, D) - 4) % D == 0
            n += 1
            ok += z and abs(Poly(p, X).resultant(Poly(2 * X**b - 3, X))) == D
            k1 += (c_of([1] * R + [0] * b, R) - 2**R * (2**b - 1)) % D == 0
    print(f"[I] 命题 4'：gamma0 = beta^R - 2（R<S/2）或 3beta^(2R-S) - 4（R>=S/2），"
          f"|Res(gamma0, 2X^b-3)| = D 且 gamma0(theta) ≡ 0 (mod D)：{ok}/{n} 对 (S,R)（2<=S<60）")
    print(f"    1-圈 1^R 0^b：c = 3^R - 2^R ≡ 2^R(2^b-1) (mod D)：{k1}/{n} 对")
    cnt, bad = 0, []
    p2, R, p3 = 1, 0, 1                     # p3 = 3^R，R 是 3^R < 2^S 的最大值
    for S in range(1, 20001):
        p2 *= 2
        while p3 * 3 < p2:
            p3 *= 3
            R += 1
        q3 = p3
        for r in range(R, max(0, R - 3), -1):
            if gcd(S, r) == 1:
                cnt += 1
                if p2 - q3 <= (p2 >> r) - 1:
                    bad.append((S, r))
            q3 //= 3
    print(f"    0 < 2^b - 1 < D：S<=20000、每个 S 取最大的三个 R，共 {cnt} 对，例外 {bad}"
          f"（(2,1) 是平凡圈）")


def part_J(box=1.3e6):
    rows, f0ok = [], True
    for S in range(6, SMAX + 1):
        for R in range(S // 2 + 1, S):
            if 3**R >= 2**S or gcd(S, R) != 1:
                continue
            b, D, thp, betas, w2, RB, RBs = LD_setup(S, R)
            Bx = 1
            while (2 * Bx + 3) ** b <= box:
                Bx += 1
            grid = (np.indices((2 * Bx + 1,) * b).reshape(b, -1).T - Bx).astype(np.int64)
            grid = grid[np.any(grid != 0, axis=1)]
            resid = (grid @ np.array(thp, dtype=np.int64)) % D
            deg = np.max(np.where(grid != 0, np.arange(b), -1), axis=1)
            vand = np.array([[z ** i for z in betas] for i in range(b)])
            lr = np.empty(len(grid))
            for s in range(0, len(grid), 200000):
                vals = grid[s:s + 200000].astype(float) @ vand
                lr[s:s + 200000] = deg[s:s + 200000] * LOG2 + np.sum(np.log(np.abs(vals)), axis=1)
            minres = np.full(D, np.inf)
            np.minimum.at(minres, resid, lr)
            for w in classes(S, R):
                c = c_of(w, R)
                G = gcd(c, D)
                co = F_of(w, S, R)
                f0ok &= co.get(0) == 1
                cs = [c_of(w[i:] + w[:i], R) % D for i in range(S)]
                divs = [lnres_vec(divide_c(RB, RBs, w2, x), betas) for x in cs]
                rows.append((math.log(D), G, lnres_dict(co, betas), divs[0], min(divs),
                             minres[c % D], min(minres[x] for x in cs), minres[0::G].min(),
                             (S, R, "".join(map(str, w)))))
    print(f"[J] 构造性候选，g = 2X^b - 3，S<={SMAX}、R>S/2 的 {len(rows)} 个旋转类"
          f"（F(0) = 1 对全部类成立：{f0ok}，故 Res(F, g) != 0）：")
    labels = ["半模多项式 F", "带余除法，u = 1", "带余除法，最佳旋转",
              "盒内最优，u = 1", "盒内最优，旋转", "盒内最优，任意 u（G11'）"]
    for name, sel in [("全部", rows), ("G > 1", [r for r in rows if r[1] > 1])]:
        print(f"    {name}（{len(sel)} 个类）：")
        for k, lab in enumerate(labels):
            ex = np.array([r[2 + k] - r[0] for r in sel])
            rat = np.array([r[2 + k] / r[0] for r in sel])
            print(f"      {lab:<16} |Res| < D 的类 {int(np.sum(ex < -1e-9)):>5}，"
                  f"ln|Res|/ln D 中位 {np.median(rat):5.2f}、最大 {rat.max():5.2f}")
    miss = [r[-1] for r in rows if not r[7] < r[0] - 1e-9]
    print(f"    盒内找不到 G11' 证书的类：{miss}（盒子 ||f||_inf <= 2 太小，第 6.5 节的证书系数到 6）")


def part_K():
    from sympy import QQ, invert
    S, R = 27, 17
    D = 2**S - 3**R
    th = theta_mod(S, R, D)
    words = ["111111011101101001011110000", "111110011111010100011011010"]
    cs = [c_of([int(ch) for ch in w], R) for w in words]
    Gs = [gcd(c, D) for c in cs]
    G = Gs[0]
    print(f"[K] (27,17) 的两个 3x+5 串：G = {Gs}，D/G = {D // G}，c mod 5 = {[c % 5 for c in cs]}，"
          f"theta mod 5 = {th % 5}")
    for name, mod, num, den in [("Q(2^(1/17))，P_D = (2a^10 - 3)", X**17 - 2, 2 * X**10 - 3, X**2 + 1),
                                ("Q(3^(1/27))，P_D = (a^17 - 2)", X**27 - 3, (X**17 - 2) * (X - 1), X**2 + 1)]:
        m = Poly(mod, X, domain=QQ)
        h = (Poly(num, X, domain=QQ) * Poly(invert(Poly(den, X, domain=QQ), m), X, domain=QQ)).rem(m)
        co = h.all_coeffs()
        integral = all(v.q == 1 for v in co)
        hz = Poly([int(v) for v in co], X)
        r = abs(int(hz.resultant(Poly(mod, X))))
        val = sum(int(v) * pow(th, i, D) for i, v in enumerate(reversed(co))) % D
        print(f"    {name}：Res({den}, {mod}) = {int(Poly(den, X).resultant(Poly(mod, X)))}，"
              f"Res(X - 1, {mod}) = {int(Poly(X - 1, X).resultant(Poly(mod, X)))}")
        print(f"      f = ({num})/({den}) mod ({mod})：整系数 {integral}，次数 {hz.degree()}，"
              f"max|系数| {max(abs(int(v)) for v in co)}；|Res(f)| = {r} = G：{r == G}；"
              f"f(theta) mod D = {val} = {val // G}·G")


def part_L(nw=60, seed=1):
    rng = random.Random(seed)
    print(f"[L] 带余除法（g = 2X^b - 3）随 b 的变化：每对 (S,R) 随机 {nw} 个串，ln|Res|/ln D 的中位数")
    print("     S   R   b    u = 1   最佳旋转   最佳旋转 |Res| < D 的比例")
    for S in range(20, 37, 2):
        R = int(S * math.log(2) / math.log(3))
        while gcd(S, R) != 1 or 3**R >= 2**S:
            R -= 1
        b, D, thp, betas, w2, RB, RBs = LD_setup(S, R)
        lnD = math.log(D)
        r1, rr = [], []
        for _ in range(nw):
            pos = set(rng.sample(range(S), R))
            w = [int(i in pos) for i in range(S)]
            vals = [lnres_vec(divide_c(RB, RBs, w2, c_of(w[i:] + w[:i], R) % D), betas) / lnD
                    for i in range(S)]
            r1.append(vals[0])
            rr.append(min(vals))
        print(f"    {S:2d}  {R:2d}  {b:2d}    {np.median(r1):5.2f}     {np.median(rr):5.2f}"
              f"          {np.mean(np.array(rr) < 1):4.2f}")


if __name__ == "__main__":
    parts = sys.argv[1:] or list("ACDEFGHIJKL")
    for p in parts:
        {"A": part_A, "C": part_C, "D": part_D, "E": part_E, "F": part_F,
         "G": part_G, "H": part_H, "I": part_I, "J": part_J, "K": part_K,
         "L": part_L}[p.upper()]()
        print()
