"""非整数部分的等比数列（G9-nondiv.md）。

gcd(S,R)=1。奇数点 x_i（合并映射有理循环），2^{a_i} x_{i+1} = 3 x_i + 1。
高度 m_0 = 0, m_{i+1} = m_i + R a_i - S，再整体平移使 min m = 0。
在 K = Q(alpha), alpha^R = 2 中 Q = sum_i x_i alpha^{m_i} 满足 (alpha^S - 3) Q = U(alpha)，U = sum_i X^{m_i}。
核对：
  1. Q 的系数 a_{m_i mod R} = 2^{floor(m_i/R)} x_i，且 (alpha^S-3)Q = U(alpha)（精确有理运算）；
  2. q = D/G 为系数的公分母，t_j = q a_j 为整数且 gcd(t_j, q) = 1；
  3. t_j == t_0 theta^{-j} (mod q)，等价地 y_i == y_0 theta^{-m_i}；
  4. sum_i y_i == y_0 U(theta^{-1}) (mod q)，且它与 F(theta^{-1}) 只差单位；
  5. ord_q(theta) > max m 时，R 个分数部分 {x_i} 两两不同；
  6. sum_i x_i 的既约分母 = q / gcd(q, F(theta^{-1}))。
运行：python -B g9_progression_check.py
"""
import math
from fractions import Fraction
from itertools import combinations
from g9_check import canon, theta_mod, gap_set


def odd_points(w, S, R):
    """有理循环 x = c/D 的奇数点及其后的 a_i（按出现顺序，从第一个 1 起）。"""
    D = 2 ** S - 3 ** R
    idx = [t for t in range(S) if w[t]]
    xs, a = [], []
    for k, t in enumerate(idx):
        c, j = 0, 0
        for u in range(S):
            if w[(t + u) % S]:
                c += 2 ** u * 3 ** (R - 1 - j)
                j += 1
        xs.append(Fraction(c, D))
        nxt = idx[(k + 1) % R]
        a.append((nxt - t) % S or S)
    return xs, a


def mul_mod(p1, p2, R):
    """Q(alpha) 中按基 alpha^0..alpha^{R-1} 的乘法，alpha^R = 2。"""
    out = [Fraction(0)] * R
    for i, u in enumerate(p1):
        if u == 0:
            continue
        for j, v in enumerate(p2):
            if v == 0:
                continue
            k = i + j
            out[k % R] += u * v * 2 ** (k // R)
    return out


def power(e, R):
    v = [Fraction(0)] * R
    v[e % R] = Fraction(2) ** (e // R)
    return v


def main(Smax=17):
    ok = {k: True for k in range(1, 7)}
    n = nq = 0
    for S in range(5, Smax + 1):
        for R in range(S // 2 + 1, S):
            if 3 ** R >= 2 ** S or math.gcd(S, R) != 1:
                continue
            D = 2 ** S - 3 ** R
            seen = set()
            for pos in combinations(range(S), R):
                w = [0] * S
                for q_ in pos:
                    w[q_] = 1
                k = canon(w)
                if k in seen:
                    continue
                seen.add(k)
                w = list(k)
                n += 1
                xs, a = odd_points(w, S, R)
                m = [0]
                for i in range(R - 1):
                    m.append(m[-1] + R * a[i] - S)
                assert m[-1] + R * a[-1] - S == 0
                mn = min(m)
                m = [v - mn for v in m]
                # 1. Q 的系数与恒等式
                coef = [None] * R
                for i in range(R):
                    j = m[i] % R
                    if coef[j] is not None:
                        ok[1] = False
                    coef[j] = xs[i] * Fraction(2) ** (m[i] // R)
                lhs = mul_mod([v - (3 if e == 0 else 0) for e, v in enumerate(power(S, R))], coef, R)
                U = [Fraction(0)] * R
                for i in range(R):
                    U = [u + v for u, v in zip(U, power(m[i], R))]
                if lhs != U:
                    ok[1] = False
                # 2. 公分母
                q = 1
                for v in coef:
                    q = q * v.denominator // math.gcd(q, v.denominator)
                G = math.gcd(D, int(xs[0] * D))
                if q != D // G:
                    ok[2] = False
                if q == 1:
                    continue
                nq += 1
                t = [int(v * q) for v in coef]
                if any(math.gcd(tj, q) != 1 for tj in t):
                    ok[2] = False
                th = theta_mod(S, R, q)
                thi = pow(th, -1, q)
                # 3. 等比数列
                if any((t[j] - t[0] * pow(thi, j, q)) % q for j in range(R)):
                    ok[3] = False
                y = [int(x * q) for x in xs]
                if any((y[i] - y[0] * pow(thi, m[i] - m[0], q) * 1) % q for i in range(R)):
                    # y_i == y_0 theta^{-(m_i - m_0)}
                    ok[3] = False
                # 4. 分子和
                Uinv = sum(pow(thi, mi - m[0], q) for mi in m) % q
                if (sum(y) - y[0] * Uinv) % q:
                    ok[4] = False
                # 6. 奇数点之和的分母
                E = gap_set(w, S, R)
                Fi = (1 + (thi - 1) * sum(pow(thi, j, q) for j in E)) % q
                if sum(xs).denominator != q // math.gcd(q, Fi):
                    ok[6] = False
                # 5. 分数部分两两不同
                o, z = 1, th
                while z != 1:
                    z = z * th % q
                    o += 1
                if o > max(m):
                    if len({yy % q for yy in y}) != R:
                        ok[5] = False
    print(f"旋转类 {n} 个，其中 q>1 的 {nq} 个")
    for k, v in ok.items():
        print(f"  核对 {k}: {'通过' if v else '失败'}")


if __name__ == "__main__":
    main()
