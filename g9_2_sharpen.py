"""G9.2 的 R 上界压缩（G9.2.md 第 4 节）。

对每个 L（R 属于 [2^L, 2^{L+1})），用严格可计算的量代替原证明的粗估：
  1. Delta 下界：最佳逼近定理。设 q_n 为 log2 3 的渐近分母中 < 2^{L+1} 的最大者，
     则对 0 < R < q_{n+1}，|S - R log2 3| >= |q_n log2 3 - p_n| =: d_L，故 Delta >= d_L ln 2；
  2. X < (R 2^W / eta + 1)/2，1/eta <= 1 + 1/Delta，W <= 1.1，k 取使 2^k 超过该界的最小整数；
  3. r = ceil((k + 1.1)/log2 3)（beta > log2 3，r 只会取大，论证仍成立）；
  4. beta - log2 3 <= eps := (1+ln R)/(3 R ln2)，于是 {f - j beta} 属于 [0, 0.1]
     蕴含 {f - j log2 3} 属于 [0, 0.1 + r eps]；F = 任意长 0.1 + r eps 的闭弧
     含 {-j log2 3}（0 <= j <= r）的最多个数；
  5. 若 2^L > (4r+6) 2^F，则该 L 段内无 W <= 1.1 的整数循环。
另：若 X 的上界 <= 2^71，则与 Barina 验证（循环元素 >= 2^71）矛盾。
运行：python -B g9_2_sharpen.py            （W <= 1.1 全流程，约 1.5 分钟）
      python -B g9_2_sharpen.py 1.3 1.5   （其他带宽，只报告 L0）
"""
import math
from mpmath import mp, mpf, log, floor, ceil

mp.dps = 1200
ALPHA = log(3) / log(2)
LN2 = log(2)
LMAX = 1600
BARINA = 71


def convergents():
    a, x = [], ALPHA
    p0, q0, p1, q1 = 1, 0, int(floor(x)), 1
    out = [(p1, q1)]
    x = x - floor(x)
    while q1 < 2 ** (LMAX + 2):
        x = 1 / x
        ai = int(floor(x))
        x -= ai
        p0, q0, p1, q1 = p1, q1, ai * p1 + p0, ai * q1 + q0
        out.append((p1, q1))
    return out


CONV = convergents()


def delta_lower(L):
    """d_L = |q_n alpha - p_n|，q_n 为 < 2^{L+1} 的最大渐近分母。"""
    best = None
    for p, q in CONV:
        if q < 2 ** (L + 1):
            best = (p, q)
    p, q = best
    return abs(q * ALPHA - p)


def max_arc(r, w):
    mp2 = mp.dps
    pts = sorted(float(((-j * ALPHA) % 1)) for j in range(r + 1))
    n = len(pts)
    ext = pts + [x + 1 for x in pts]
    best, hi = 0, 0
    for i in range(n):
        if hi < i:
            hi = i
        while hi + 1 < i + n and ext[hi + 1] <= ext[i] + w:
            hi += 1
        best = max(best, hi - i + 1)
    return best


def scan(Wb=mpf('1.1')):
    rows = []
    for L in range(1, LMAX + 1):
        d = delta_lower(L)
        inv_eta = 1 + 1 / (d * LN2)
        xb = (mpf(2) ** (L + 1) * mpf(2) ** Wb * inv_eta + 1) / 2
        k = int(floor(log(xb, 2))) + 1
        r = int(ceil((k + Wb) / ALPHA))
        eps = (1 + (L + 1) * LN2) / (3 * mpf(2) ** L * LN2)
        w = (Wb - 1) + r * eps
        F = r + 1 if w >= 1 else max_arc(r, float(w) + 1e-12)
        logP = math.log2(4 * r + 6) + F
        rows.append(dict(L=L, k=k, r=r, F=F, logP=logP, contra=L > logP,
                         barina=float(log(xb, 2)) <= BARINA, log2X=float(log(xb, 2))))
    return rows


def verify_small(e=26):
    """独立核对：2^e 以下每个 n >= 2 都会降到自身以下，故全部到达 1。"""
    import numpy as np
    start = np.arange(3, 1 << e, 4, dtype=np.int64)   # 偶数与 n = 1 (mod 4) 显然下降
    cur, steps = start.copy(), 0
    while cur.size:
        cur = np.where(cur & 1 == 1, (3 * cur + 1) >> 1, cur >> 1)
        keep = cur >= start
        cur, start = cur[keep], start[keep]
        steps += 1
    print(f"2^{e} 以下的 n 全部到达 1（最长下降 {steps} 步）")


def band(Wb):
    rows = scan(mpf(Wb))
    bad = [x for x in rows if not x['contra']]
    L0 = (max(x['L'] for x in bad) + 1) if bad else 1
    mx = max((x['log2X'] for x in bad), default=0)
    print(f"W <= {Wb}: 计数矛盾对 L >= {L0} 成立；L < {L0} 时 log2 X 上界最大 {mx:.2f}")


def main():
    import sys
    if len(sys.argv) > 1:
        for Wb in sys.argv[1:]:
            band(Wb)
        return
    rows = scan()
    bad = [x for x in rows if not x['contra']]
    L0 = (max(x['L'] for x in bad) + 1) if bad else 1
    print(f"计数矛盾对所有 L >= {L0}（到 {LMAX}）成立  =>  W <= 1.1 的整数循环有 R < 2^{L0}")
    print("计数失败的 L 段（列出 log2 X 上界、k、r、F、log2 P）：")
    for x in bad[-8:]:
        print(f"  L={x['L']:4d} log2X<{x['log2X']:7.2f} k={x['k']:4d} r={x['r']:4d} F={x['F']:3d} "
              f"log2P={x['logP']:6.2f}  Barina 排除: {x['barina']}")
    left = [x['L'] for x in bad if not x['barina']]
    print(f"计数失败且 Barina（2^{BARINA}）也排除不了的 L：{left if left else '无'}")
    for L in (100, 500, 1000, 1540):
        x = rows[L - 1]
        print(f"  参考 L={L}: k={x['k']} (原证明 {math.ceil(14.3*L+1.1+10)}), r={x['r']}, F={x['F']}, "
              f"F/(r+1)={x['F']/(x['r']+1):.3f}, log2P={x['logP']:.1f}")
    verify_small(26)


if __name__ == "__main__":
    main()
