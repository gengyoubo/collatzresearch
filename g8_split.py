"""G8 接合矩阵的四块分解：精确整数核对与小范围探索。

B = N + H + P + I*，见 G8-split.md。只用 Python 标准库，全部精确运算。
运行：python -B g8_split.py
"""
from fractions import Fraction
from itertools import combinations
from math import comb


def word_data(S, odd_pos):
    """奇偶串（odd_pos 为奇数步位置）→ (R, c, D)。"""
    R = len(odd_pos)
    c = sum(2 ** s * 3 ** (R - 1 - j) for j, s in enumerate(odd_pos))
    return R, c, 2 ** S - 3 ** R


def taylor_shift(coeffs, alpha):
    """coeffs[k] 为 Y^k 系数；返回 p(alpha + Z) 的系数（低次在前）。"""
    n = len(coeffs)
    out = [0] * n
    for k, a in enumerate(coeffs):
        for j in range(k + 1):
            out[j] += a * comb(k, j) * alpha ** (k - j)
    return out


def F_coeffs(S, odd_pos, a):
    """F(Y) = a(Y^R - 2^S) + sum 2^{s_j} Y^{R-1-j}，低次在前。"""
    R = len(odd_pos)
    co = [0] * (R + 1)
    co[R] += a
    co[0] -= a * 2 ** S
    for j, s in enumerate(odd_pos):
        co[R - 1 - j] += 2 ** s
    return co


def matmul(X, Y):
    n, m, p = len(X), len(Y), len(Y[0])
    return [[sum(X[i][k] * Y[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def det(M):
    M = [[Fraction(x) for x in row] for row in M]
    n, d = len(M), Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for k in range(i, n):
                M[r][k] -= f * M[i][k]
    return d


def pieces(A):
    n = len(A)
    Z = lambda: [[0] * n for _ in range(n)]
    N, H, P, I_ = Z(), Z(), Z(), Z()
    for k in range(1, n):
        N[k][k - 1] = -5
        I_[k][k] = 1
    for j in range(n - 1):
        H[0][j] = A[j]
    P[0][n - 1] = A[n - 1]
    return N, H, P, I_


def check_word(S, odd_pos, a):
    R, c, D = word_data(S, odd_pos)
    A = taylor_shift(F_coeffs(S, odd_pos, a), -2)
    n = R + 1
    N, H, P, I_ = pieces(A)
    B = [[N[i][j] + H[i][j] + P[i][j] + I_[i][j] for j in range(n)] for i in range(n)]
    Id = [[int(i == j) for j in range(n)] for i in range(n)]
    L = [[5 ** (i - j) if j <= i else 0 for j in range(n)] for i in range(n)]
    IpN = [[Id[i][j] + N[i][j] for j in range(n)] for i in range(n)]
    # 1. J = I*(I+N)，(I+N) L = I
    J = [[N[i][j] + I_[i][j] for j in range(n)] for i in range(n)]
    assert matmul(I_, IpN) == J
    assert matmul(IpN, L) == Id
    # 幂零 / 幂等 / 秩一
    assert all(x == 0 for row in matmul(P, P) for x in row)
    assert matmul(I_, I_) == I_
    # 2. det B = <A, kappa>，kappa 是 J 的核
    kappa = [5 ** j for j in range(n)]
    assert all(sum(J[i][j] * kappa[j] for j in range(n)) == 0 for i in range(n))
    assert det(B) == sum(A[j] * kappa[j] for j in range(n)) == c - a * D
    # 3. A_R = a
    assert A[R] == a
    # 4. BL 第一行 = F(-2+Z) 除以 (Z-5) 的综合除法：[余数 | 商式系数]
    BL = matmul(B, L)
    row = BL[0]
    for i in range(1, n):
        assert BL[i] == I_[i]
    assert row[0] == c - a * D
    # 商式 Q(-2+Z) 的系数（低次在前）为 row[1:]
    # Y 坐标下的 Horner 值 h_j = 3^j a + sum_{i<j} 3^{j-1-i} 2^{s_i}
    h = []
    acc = a
    for j, s in enumerate(odd_pos):
        h.append(acc)
        acc = 3 * acc + 2 ** s
    assert acc - a * 2 ** S == c - a * D
    Qy = [h[R - 1 - k] for k in range(R)]  # Y^k 系数
    assert taylor_shift(Qy, -2) == row[1:]
    # h_j = 2^{s_j} * y_j，y 是 a 沿 w 的强制有理轨道
    y = Fraction(a)
    t = 0
    for j, s in enumerate(odd_pos):
        while t < s:
            y /= 2
            t += 1
        assert 2 ** s * y == h[j]
        y = (3 * y + 1) / 2
        t += 1
    return R, c, D


def rotation_numerators(S, bits):
    out = []
    for t in range(S):
        rb = bits[t:] + bits[:t]
        pos = [i for i, b in enumerate(rb) if b]
        out.append(word_data(S, pos)[1])
    return out


def main():
    # (1)–(4)：所有 S<=11 的串，候选 a 取 0..floor(c/D)+2
    n_checked = 0
    for S in range(2, 12):
        for R in range(1, S + 1):
            if 3 ** R >= 2 ** S:
                continue
            for pos in combinations(range(S), R):
                _, c, D = word_data(S, list(pos))
                for a in range(0, c // D + 3):
                    check_word(S, list(pos), a)
                    n_checked += 1
    print(f"四块分解与综合除法：{n_checked} 个 (串, a) 全部通过")

    # (5)：r_t ≡ floor(x_t) + w_t (mod 2)；满秩 ⇔ 存在奇偶失配
    stats = {}
    n5 = 0
    for S in range(2, 15):
        for R in range(1, S + 1):
            if 3 ** R >= 2 ** S:
                continue
            for pos in combinations(range(S), R):
                bits = [0] * S
                for p in pos:
                    bits[p] = 1
                D = 2 ** S - 3 ** R
                cs = rotation_numerators(S, bits)
                mism = []
                for t in range(S):
                    q, r = divmod(cs[t], D)
                    assert cs[t] % 2 == bits[t]
                    assert r % 2 == (q + bits[t]) % 2
                    # 进位 kappa_t = 2 q_{t+1} - 3^b q_t - b
                    q1 = cs[(t + 1) % S] // D
                    kap = 2 * q1 - 3 ** bits[t] * q - bits[t]
                    assert kap % 2 == r % 2
                    assert (kap in (-1, 0)) if bits[t] == 0 else (kap in (-1, 0, 1, 2))
                    if q % 2 != bits[t]:
                        mism.append(t)
                # (6) 进位加权分子：E_{t+1} = 3^b E_t + 2^t kappa_t，E_t D = 3^{o_t} r_0 - 2^t r_t，E_S = -r_0
                E, o = 0, 0
                r0 = cs[0] % D
                for t in range(S):
                    q, r = divmod(cs[t], D)
                    assert E * D == 3 ** o * r0 - 2 ** t * r
                    kap = 2 * (cs[(t + 1) % S] // D) - 3 ** bits[t] * q - bits[t]
                    # (7) 第一行的 Horner 值：h_j = 2^{s_j} q_{s_j} - E_{s_j}（a = q_0）
                    if bits[t]:
                        hj = 3 ** o * (cs[0] // D) + sum(
                            3 ** (o - 1 - i) * 2 ** s for i, s in enumerate(
                                [u for u in range(t) if bits[u]]))
                        assert hj == 2 ** t * q - E
                    E = 3 ** bits[t] * E + 2 ** t * kap
                    o += bits[t]
                assert E == -r0
                integral = cs[0] % D == 0
                assert integral == (len(mism) == 0)
                n5 += 1
                if not integral and S >= 10:
                    frac = len(mism) / S
                    key = S
                    lo, hi, tot, cnt = stats.get(key, (1, 0, 0, 0))
                    stats[key] = (min(lo, frac), max(hi, frac), tot + frac, cnt + 1)
    print(f"奇偶失配判据：{n5} 个串全部通过（含整数循环 1-2）")
    print("S  失配位置占比 最小/平均/最大（非整数串）")
    for S in sorted(stats):
        lo, hi, tot, cnt = stats[S]
        print(f"{S:2d}  {lo:.3f} / {tot / cnt:.3f} / {hi:.3f}   ({cnt} 串)")


def min_mismatch(Smax):
    """G8 范围（R>=3，S<2R，首位为奇数步）内非整数串的最少失配数。"""
    for S in range(5, Smax + 1):
        best, hist = None, {}
        for R in range(3, S + 1):
            if 3 ** R >= 2 ** S or S >= 2 * R:
                continue
            D = 2 ** S - 3 ** R
            for pos in combinations(range(1, S), R - 1):
                bits = [0] * S
                for p in (0,) + pos:
                    bits[p] = 1
                cs = rotation_numerators(S, bits)
                if cs[0] % D == 0:
                    continue
                m = sum((c % D) % 2 for c in cs)
                hist[m] = hist.get(m, 0) + 1
                if best is None or m < best[0]:
                    best = (m, R, "".join(map(str, bits)))
        if best:
            print(S, "最少失配", best, "分布最低三档", sorted(hist.items())[:3])


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 3 and sys.argv[1] == "--min":
        min_mismatch(int(sys.argv[2]))
    else:
        main()
