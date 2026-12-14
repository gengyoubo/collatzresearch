"""D 中是否存在对所有串都“吸收不了”的因子（G9-witness.md）。

对 gcd(S,R)=1、D = 2^S - 3^R > 0，对每个素数幂 p^e || D（p^e <= MMAX），
用位掩码 DP 求 {c(w) mod p^e : w 取遍所有含 R 个 1 的长 S 串} 是否含 0。
若某个 p^e 的像不含 0，则它是“普适见证”：该 (S,R) 下没有任何串满足 D | c(w)。
c(w) = sum_j 2^{s_j} 3^{R-1-j}；p | c(w) 对旋转不变（2 c_{t+1} = 3^{w_t} c_t + w_t D）。
第二部分（--cycle）：只看循环相关范围 S/2 < R < S log_3 2，求“最小不可吸收因子”
  d* = 最小的 d | D（d > 1），使没有任何串满足 d | c(w)；与旋转类数 N/S 比较。
运行：python -B g9_witness_check.py [SMAX]            （普适素数幂见证，全部 R）
      python -B g9_witness_check.py --cycle [SMAX]    （循环范围内的 d*）
"""
import math
import sys
from sympy import factorint


def zero_reachable(S, R, m):
    """所有 C(S,R) 个串的 c(w) mod m 中是否出现 0；同时返回像的大小。"""
    full = (1 << m) - 1
    masks = [0] * (R + 1)
    masks[0] = 1
    p3 = [pow(3, R - 1 - j, m) for j in range(R)]
    p2 = 1
    for t in range(S):
        lo = max(0, R - (S - t))
        for j in range(min(t, R - 1), lo - 1, -1):
            mk = masks[j]
            if not mk:
                continue
            a = p2 * p3[j] % m
            rot = ((mk << a) | (mk >> (m - a))) & full if a else mk
            masks[j + 1] |= rot
        if lo > 0:
            masks[lo - 1] = 0
        p2 = p2 * 2 % m
    return bool(masks[R] & 1), bin(masks[R]).count("1")


def main(SMAX=26, MMAX=8 * 10 ** 7):
    rows = []
    for S in range(3, SMAX + 1):
        for R in range(1, S):
            D = 2 ** S - 3 ** R
            if D <= 1 or math.gcd(S, R) != 1:
                continue
            N = math.comb(S, R)
            f = factorint(D)
            P = max(f)
            uni, tested, untested = [], 0, []
            for p, e in sorted(f.items()):
                m = p ** e
                if m > MMAX:
                    untested.append(m)
                    continue
                z, img = zero_reachable(S, R, m)
                tested += 1
                if not z:
                    uni.append((m, img))
            rows.append((S, R, D, N, f, P, uni, untested))
            tag = "普适见证 " + ", ".join(f"{m}(像 {img}/{m})" for m, img in uni) if uni else "无"
            if untested:
                tag += f"；未测 {untested}"
            print(f"S={S:2d} R={R:2d} D={D:<10d} C(S,R)={N:<9d} D={dict(f)}  log P/log N={math.log(P)/math.log(N):5.2f}  {tag}",
                  flush=True)
    have = [r for r in rows if r[6]]
    print(f"\n共 {len(rows)} 组 (S,R)；有普适见证的 {len(have)} 组")
    ratio_hit = [math.log(r[5]) / math.log(r[3]) for r in have]
    ratio_no = [math.log(r[5]) / math.log(r[3]) for r in rows if not r[6] and not r[7]]
    if ratio_hit:
        print(f"  有普适见证时 log P(D)/log C(S,R) 的最小值 {min(ratio_hit):.2f}")
    if ratio_no:
        print(f"  无普适见证（且全部测过）时 log P(D)/log C(S,R) 的最大值 {max(ratio_no):.2f}")


def divisors(f):
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return sorted(ds)


def cycle_part(SMAX=26, MMAX=8 * 10 ** 7):
    print("循环范围 S/2 < R < S log_3 2，gcd(S,R)=1：")
    print("   S  R          D   旋转类 N/S        d*   d*/(N/S)   D/(N/S)")
    rat = []
    for S in range(5, SMAX + 1):
        for R in range(S // 2 + 1, S):
            D = 2 ** S - 3 ** R
            if D <= 1 or math.gcd(S, R) != 1:
                continue
            cls = math.comb(S, R) / S
            dstar = None
            for d in divisors(factorint(D))[1:]:
                if d > MMAX:
                    break
                if not zero_reachable(S, R, d)[0]:
                    dstar = d
                    break
            ds = f"{dstar:9d}  {dstar / cls:9.3f}" if dstar else "     >MMAX         -"
            print(f"  {S:2d} {R:2d} {D:10d} {cls:12.1f} {ds} {D / cls:9.2f}", flush=True)
            if dstar:
                rat.append(dstar / cls)
    rat.sort()
    print(f"d*/(N/S)：最小 {rat[0]:.3f}，中位数 {rat[len(rat)//2]:.3f}，最大 {rat[-1]:.3f}（{len(rat)} 组）")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "--cycle":
        cycle_part(*[int(v) for v in a[1:]])
    else:
        main(*[int(v) for v in a])
