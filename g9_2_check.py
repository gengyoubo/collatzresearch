"""G9.2：W <= 1.1 => R < 2^1600 的复核（G9.2.md）。

1. 常数：|log2 3 - 1054/665|、旋转偏差、格点计数、k/r 的线性界、最后不等式及其单调性；
2. 计数引理的暴力核对：对小参数 (S,R) 构造所有 W <= 1.1 的串（逐位自由选 e），
   比较奇数切口长 k 前缀的实际个数与 (4r+6) 2^{F(r)}，
   其中 F(r) 是 r+1 个连续切口中小数部分落在 [0, 0.1] 的最大个数（用真实 beta 计算）。
运行：python -B g9_2_check.py
"""
import math
from fractions import Fraction as Fr
from itertools import product
from mpmath import mp, mpf, log

mp.dps = 60


def constants():
    l23 = log(3) / log(2)
    err = abs(l23 - mpf(1054) / 665)
    print(f"|log2 3 - 1054/665| = {mp.nstr(err, 6)}  (< 5e-7: {err < mpf('5e-7')})")
    print(f"1054/665 是 log2 3 的连分数渐近分数，gcd = {math.gcd(1054, 665)}")
    # R >= 2^1600 时 beta - log2 3 <= (1+ln R)/(3 R ln2)
    R = mpf(2) ** 1600
    print(f"R=2^1600 时 (1+ln R)/(3R ln2) = {mp.nstr((1 + log(R)) / (3 * R * log(2)), 3)}")
    dev = 664 * mpf('1e-6')
    cnt = 665 * (mpf('0.1') + 2 * dev)
    print(f"扩张区间格点数 665(0.1+2*{dev}) = {mp.nstr(cnt, 8)}，至多 {int(cnt) + 1} 个")
    # k <= 14.3L + 12.1, r+1 <= (k+W)/beta + 2
    a = Fr(143, 10) / Fr(158, 100)
    b = (Fr(121, 10) + Fr(11, 10)) / Fr(158, 100) + 2
    print(f"r+1 <= {float(a):.5f} L + {float(b):.4f}  （截图用 9.1L + 11）")
    c1 = 1 - Fr(69) * Fr(91, 10) / 665
    c0 = Fr(69) * 11 / 665 + 69
    print(f"系数 1 - 69*9.1/665 = {c1} = {float(c1):.8f}，常数 {c0} = {float(c0):.8f}")
    f = lambda L: float(c1) * L - float(c0) - math.log2(36.4 * L + 50)
    print(f"L=1600: 左 {float(c1)*1600:.6f}，右 {float(c0)+math.log2(36.4*1600+50):.6f}")
    # 找最小的 L 使不等式失败（即左 > 右）
    lo = next(L for L in range(1, 5000) if f(L) > 0)
    print(f"左 > 右 从 L = {lo} 起一直成立（导数比较：右侧导数 <= {36.4/((36.4*lo+50)*math.log(2)):.5f}）")


def prefixes(pos, S, k):
    out = set()
    sset = set(pos)
    for s in pos:
        out.add(tuple(1 if (s + t) % S in sset else 0 for t in range(k)))
    return out


def lemma_check(Smax=40, k_list=(4, 6, 8, 10)):
    worst = 0.0
    tested = 0
    for S in range(8, Smax + 1):
        for R in range(S // 2 + 1, S):
            if 3 ** R >= 2 ** S:
                continue
            beta = Fr(S, R)
            # 相位 c 取若干值：s_i = floor(i beta + c) + e_i，e_i 仅在 frac <= 0.1 时可为 1
            seen = set()
            for cnum in range(0, 40):
                c = Fr(cnum, 40)
                fr = [(i * beta + c) - math.floor(i * beta + c) for i in range(R)]
                base = [math.floor(i * beta + c) for i in range(R)]
                free = [i for i in range(R) if fr[i] <= Fr(1, 10)]
                if len(free) > 12:
                    continue
                for es in product((0, 1), repeat=len(free)):
                    e = [0] * R
                    for i, v in zip(free, es):
                        e[i] = v
                    s = [b + v for b, v in zip(base, e)]
                    if len(set(x % S for x in s)) < R or any(s[i + 1] <= s[i] for i in range(R - 1)) \
                            or s[-1] - s[0] >= S:
                        continue
                    h = [s[i] - i * beta for i in range(R)]
                    if max(h) - min(h) > Fr(11, 10):
                        continue
                    key = tuple(sorted(x % S for x in s))
                    if key in seen:
                        continue
                    seen.add(key)
                    for k in k_list:
                        if k > S:
                            continue
                        P = len(prefixes([x % S for x in s], S, k))
                        r = math.ceil((k + Fr(11, 10)) / beta)
                        # F(r)：任意相位下 r+1 个连续切口中小数部分落 [0,0.1] 的最大个数
                        F = 0
                        for fnum in range(0, 400):
                            f0 = Fr(fnum, 400)
                            cnt = sum(1 for j in range(r + 1)
                                      if (f0 - j * beta) - math.floor(f0 - j * beta) <= Fr(1, 10))
                            F = max(F, cnt)
                        bound = (4 * r + 6) * 2 ** F
                        tested += 1
                        worst = max(worst, P / bound)
                        assert P <= bound, (S, R, k, P, bound)
    print(f"计数引理：{tested} 个（串, k）组合，实际前缀数 / 上界 最大 {worst:.4f}，无违反")


if __name__ == "__main__":
    constants()
    lemma_check()
