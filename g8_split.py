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


def few_mismatch(Smax, mmax):
    """G8 范围内失配数 <= mmax 的非整数串（按旋转去重，取字典序最大的旋转）。"""
    for S in range(5, Smax + 1):
        found = {}
        for R in range(3, S + 1):
            if 3 ** R >= 2 ** S or S >= 2 * R:
                continue
            D = 2 ** S - 3 ** R
            for pos in combinations(range(1, S), R - 1):
                bits = [0] * S
                for p in (0,) + pos:
                    bits[p] = 1
                c = 0
                for t in range(S):
                    c = 3 ** bits[t] * c + bits[t] * 2 ** t
                if c % D == 0:
                    continue
                cs = [c]
                for t in range(S - 1):
                    cs.append((3 ** bits[t] * cs[-1] + bits[t] * D) // 2)
                m = sum((x % D) & 1 for x in cs)
                if m > mmax:
                    continue
                key = max("".join(map(str, bits[t:] + bits[:t])) for t in range(S))
                if key in found:
                    continue
                qs = [x // D for x in cs]
                kap = [2 * qs[(t + 1) % S] - 3 ** bits[t] * qs[t] - bits[t] for t in range(S)]
                found[key] = (m, R, max(qs), sorted(set(k for k in kap if k)))
        for k, v in sorted(found.items(), key=lambda kv: kv[1]):
            print(S, k, "失配=%d R=%d 最大下取整=%d 非零进位=%s" % v)


def family(kmax):
    """单失配族 W_k：下取整轨道 2→3→5→9→…→4→2 再接 k 圈 1→2。核对 r_0 = 3^{R-3}。"""
    base = [2, 3, 5, 9, 14, 7, 11, 17, 26, 13, 20, 10, 5, 8, 4]
    for k in range(kmax + 1):
        fl = base + [2, 1] * k
        bits = [1] + [x % 2 for x in fl[1:]]
        S, R = len(bits), sum(bits)
        D = 2 ** S - 3 ** R
        assert S < 2 * R and 3 ** R < 2 ** S
        c = 0
        for t in range(S):
            c = 3 ** bits[t] * c + bits[t] * 2 ** t
        cs = [c]
        for t in range(S - 1):
            cs.append((3 ** bits[t] * cs[-1] + bits[t] * D) // 2)
        assert [x // D for x in cs] == fl
        assert sum((x % D) & 1 for x in cs) == 1
        assert c % D == 3 ** (R - 3)
    print(f"W_0..W_{kmax}：下取整轨道、单失配、r_0 = 3^(R-3) 全部成立")


def shadow_heads(m, L):
    """平凡循环的稳定影子族。从整数 2 出发强制走串 h（第一次失配在 2 处或先走到 1 再失配），
    共 m 次失配；轨道首次回到 (2,3) 时结束。返回 (h, 下取整, 是否不可约)。
    不可约：中途没有回到 (2,3)（否则是两段影子用平凡循环接起来的复合）。"""
    from fractions import Fraction as Fr
    out = []

    def go(y, bits, fl, used, inner):
        t = len(bits)
        if t > 0 and 2 < y < 3:
            if used == m:
                out.append((bits[:], fl[:], not inner))
                return
            if used == 0:
                return
            inner = True
        if t >= L:
            return
        p = (y.numerator // y.denominator) % 2
        for b in (p, 1 - p):
            nu = used + (b != p)
            if nu > m:
                continue
            if used == 0 and b == p and not (t == 0 and y == 2):
                continue  # 第一次失配只能在 2 处，或先 2→1 再在 1 处
            bits.append(b)
            fl.append(y.numerator // y.denominator)
            go((3 ** b * y + b) / 2, bits, fl, nu, inner)
            bits.pop()
            fl.pop()

    go(Fr(2), [], [], 0, False)
    return out


def shadow(m, L, K):
    """列出 m 次失配的稳定影子族：精确核对 h·(01)^k 在 k<=K 上何时生效。"""
    seen = set()
    for bits, fl, irred in shadow_heads(m, L):
        if tuple(fl) in seen:
            continue
        seen.add(tuple(fl))
        S0 = len(bits)
        ok = []
        for k in range(K + 1):
            w = bits + [0, 1] * k
            S, R = len(w), sum(w)
            D = 2 ** S - 3 ** R
            good = False
            if D > 0:
                c = 0
                for t in range(S):
                    c = 3 ** w[t] * c + w[t] * 2 ** t
                if c % D:
                    cs = [c]
                    for t in range(S - 1):
                        cs.append((3 ** w[t] * cs[-1] + w[t] * D) // 2)
                    good = ([x // D for x in cs[:S0]] == fl and
                            sum((x % D) & 1 for x in cs) == m)
            ok.append(good)
        kmin = ok.index(True) if True in ok else None
        print("%s S0=%d R0=%d S0<2R0=%s 生效k>=%s 此后一直成立=%s | %s" % (
            "不可约" if irred else "复合  ", S0, sum(bits), S0 < 2 * sum(bits), kmin,
            kmin is not None and all(ok[kmin:]), " ".join(map(str, fl))))


def _exact_cycle(w):
    """串 w 的有理循环：返回 (各点下取整, 失配数)，整数循环或 D<=0 返回 None。"""
    S, R = len(w), sum(w)
    D = 2 ** S - 3 ** R
    if D <= 0:
        return None
    c = 0
    for t in range(S):
        c = 3 ** w[t] * c + w[t] * 2 ** t
    if c % D == 0:
        return None
    cs = [c]
    for t in range(S - 1):
        cs.append((3 ** w[t] * cs[-1] + w[t] * D) // 2)
    return [x // D for x in cs], sum((x % D) & 1 for x in cs)


def trivial_families(m, L, K):
    """平凡循环附近的全部族 h(01)^k，按起点小数部分 eps 的区间分支：
    x_t = alpha + beta*eps，eps 在 [lo, hi) 内时下取整固定。头部从下取整 2 出发，
    到某个下取整为 2 的点结束，期间失配恰 m 次。再由闭合条件
    eps_k = (3/4)^k (alpha-2) / (1 - (3/4)^k beta) 求出可行的 k，并精确核对。
    返回 {头部下取整元组: (头部串, 可行 k 列表, lo)}。"""
    from fractions import Fraction as Fr
    fam = {}

    def record(bits, fl, lo, hi, al, be):
        S0 = len(bits)
        ks = []
        for k in range(K + 1):
            lam = Fr(3, 4) ** k
            den = 1 - lam * be
            if den <= 0:
                continue
            eps = lam * (al - 2) / den
            if not (lo <= eps < hi) or eps <= 0:
                continue
            w = bits + [0, 1] * k
            r = _exact_cycle(w)
            if r and r[0][:S0] == fl and r[1] == m:
                ks.append(k)
        if ks:
            key = tuple(fl)
            old = fam.get(key)
            fam[key] = (bits[:], sorted(set(ks) | set(old[1] if old else [])),
                        min(lo, old[2]) if old else lo)

    def go(lo, hi, al, be, bits, fl, used):
        t = len(bits)
        flo = (al + be * lo).__floor__()
        fhi = (al + be * hi).__ceil__() - 1
        for n in range(flo, fhi + 1):
            a = max(lo, (n - al) / be)
            b = min(hi, (n + 1 - al) / be)
            if a >= b:
                continue
            if t > 0 and n == 2 and used == m:
                record(bits, fl, a, b, al, be)
            if t >= L:
                continue
            p = n % 2
            for bb in (p, 1 - p):
                nu = used + (bb != p)
                if nu > m:
                    continue
                bits.append(bb)
                fl.append(n)
                go(a, b, (3 ** bb * al + bb) / 2, 3 ** bb * be / 2, bits, fl, nu)
                bits.pop()
                fl.pop()

    go(Fr(0), Fr(1), Fr(2), Fr(1), [], [], 0)
    return fam


def _strip(bits, fl, ks):
    """剥掉头部首尾按奇偶走的平凡循环圈 (2,1)，计入 k。"""
    bits, fl, sh = bits[:], fl[:], 0
    while len(fl) > 2 and fl[:2] == [2, 1] and bits[:2] == [0, 1] and fl[2] == 2:
        bits, fl, sh = bits[2:], fl[2:], sh + 1
    while len(fl) > 2 and fl[-2:] == [2, 1] and bits[-2:] == [0, 1]:
        bits, fl, sh = bits[:-2], fl[:-2], sh + 1
    return bits, fl, [k + sh for k in ks]


def families(m, L, K, show_composite=False):
    """打印平凡循环附近、失配恰为 m 的族。稳定：eps 区间以 0 为左端，k 充分大后一直成立；
    过渡：只在有限个 k 上成立。复合：头部中途回到下取整 2（多段用平凡循环接起来）。"""
    fam = trivial_families(m, L, K)
    merged = {}
    for fl, (bits, ks, lo) in fam.items():
        b2, f2, k2 = _strip(bits, list(fl), ks)
        key = tuple(f2)
        old = merged.get(key)
        merged[key] = (b2, sorted(set(k2) | set(old[1] if old else [])),
                       min(lo, old[2]) if old else lo)
    rows = []
    for fl, (bits, ks, lo) in merged.items():
        comp = 2 in fl[1:]
        rows.append(("复合" if comp else ("稳定" if lo == 0 else "过渡"), len(bits), fl,
                     sum(bits), ks))
    count = {}
    for r in rows:
        count[r[0]] = count.get(r[0], 0) + 1
    print("m=%d：%s" % (m, "，".join("%s %d 个" % kv for kv in sorted(count.items()))))
    for kind, S0, fl, R0, ks in sorted(rows, key=lambda r: (r[0], r[1], r[2])):
        if kind == "复合" and not show_composite:
            continue
        ks = [k for k in ks if k <= K]
        shown = ks if len(ks) <= 6 else ks[:3] + ["…"] + ks[-1:]
        print("%s S0=%d R0=%d G8=%s k=%s | %s" % (kind, S0, R0, S0 < 2 * R0, shown,
                                                  " ".join(map(str, fl))))


def cover(Smax, m, L):
    """G8 范围内 S<=Smax、失配<=m 的非整数串，有多少能写成平凡循环附近的族。"""
    pred = set()
    for mm in range(1, m + 1):
        for fl, (bits, ks, lo) in trivial_families(mm, L, Smax).items():
            for k in ks:
                w = bits + [0, 1] * k
                if len(w) <= Smax:
                    pred.add(max("".join(map(str, w[t:] + w[:t])) for t in range(len(w))))
    miss = []
    total = 0
    seen = set()
    for S in range(5, Smax + 1):
        for R in range(3, S + 1):
            if 3 ** R >= 2 ** S or S >= 2 * R:
                continue
            for pos in combinations(range(1, S), R - 1):
                bits = [0] * S
                for q in (0,) + pos:
                    bits[q] = 1
                r = _exact_cycle(bits)
                if r is None or r[1] > m:
                    continue
                key = max("".join(map(str, bits[t:] + bits[:t])) for t in range(S))
                if key in seen:
                    continue
                seen.add(key)
                total += 1
                if key not in pred:
                    miss.append((key, r[1], min(r[0]), max(r[0])))
    print("G8 范围、S<=%d、失配<=%d 的非整数串（按旋转去重）共 %d 条，"
          "落在平凡循环附近族中的 %d 条，未覆盖 %d 条：" % (Smax, m, total, total - len(miss), len(miss)))
    for key, mm, lo, hi in miss:
        print("  %s 失配=%d 下取整范围=[%d,%d]" % (key, mm, lo, hi))


def isolated_loops(m, qmax, L, vmax=10 ** 7):
    """不经过 1、2 的少失配环（完整搜索）。以环上最小下取整 q0（3<=q0<=qmax）为起点，
    x_t = alpha + beta*eps，eps 在 [0,1) 的子区间上分支，下取整始终 >= q0。回到 q0 且失配
    恰为 m 时由 eps = (alpha-q0)/(1-beta) 闭合，再精确核对。长度 <= L。
    返回 {规范串: (S, R, 下取整轨道)}。"""
    from fractions import Fraction as Fr
    found = {}

    def go(q0, lo, hi, al, be, bits, fl, used):
        t = len(bits)
        flo = (al + be * lo).__floor__()
        fhi = (al + be * hi).__ceil__() - 1
        for n in range(max(flo, q0), min(fhi, vmax) + 1):
            a = max(lo, (n - al) / be)
            b = min(hi, (n + 1 - al) / be)
            if a >= b:
                continue
            if t > 0 and n == q0 and used == m and be < 1:
                eps = (al - q0) / (1 - be)
                if a <= eps < b and eps > 0:
                    r = _exact_cycle(bits)
                    if r and r[1] == m and r[0] == fl:
                        key = max("".join(map(str, bits[u:] + bits[:u])) for u in range(t))
                        found.setdefault(key, (t, sum(bits), fl[:]))
            if t >= L:
                continue
            p = n % 2
            for bb in (p, 1 - p):
                nu = used + (bb != p)
                if nu > m:
                    continue
                bits.append(bb)
                fl.append(n)
                go(q0, a, b, (3 ** bb * al + bb) / 2, 3 ** bb * be / 2, bits, fl, nu)
                bits.pop()
                fl.pop()

    for q0 in range(3, qmax + 1):
        go(q0, Fr(0), Fr(1), Fr(q0), Fr(1), [], [], 0)
    return found


def isolated(m, qmax, L):
    found = isolated_loops(m, qmax, L)
    rows = sorted(found.items(), key=lambda kv: (kv[1][0], kv[0]))
    print("失配=%d，最小下取整 3..%d，长度<=%d：共 %d 条（按旋转去重）" % (m, qmax, L, len(rows)))
    for key, (S, R, fl) in rows:
        print("S=%d R=%d G8=%s 下取整 %d..%d | %s" % (S, R, S < 2 * R, min(fl), max(fl),
                                                     " ".join(map(str, fl))))


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 3 and sys.argv[1] == "--min":
        min_mismatch(int(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "--few":
        few_mismatch(int(sys.argv[2]), int(sys.argv[3]))
    elif len(sys.argv) == 5 and sys.argv[1] == "--shadow":
        shadow(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif len(sys.argv) == 5 and sys.argv[1] == "--families":
        families(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif len(sys.argv) == 5 and sys.argv[1] == "--cover":
        cover(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif len(sys.argv) == 5 and sys.argv[1] == "--isolated":
        isolated(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--family":
        family(int(sys.argv[2]))
    else:
        main()
