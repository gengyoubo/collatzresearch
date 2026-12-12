"""轨迹奇偶序列的统计特征（README 第 24 节，实验一）。

对 k 位的随机奇数 n，沿 T_q(x) = x/2 或 (3x+q)/2 走 L = 3k 步（值降到 2^(k/4) 以下就停），
把步数分成视界内（t < k：前 k 位奇偶由 n mod 2^k 唯一决定，严格均匀独立）和视界外（t ≥ k）。
比较 i.i.d. 公平硬币模型：
  P(1)、P(1|前一位 1)、P(1|前一位 0)、P(1|前两位 11)，
  长度 w 窗口内 1 的个数的方差 / (w/4)（>1 表示正相关、<1 表示负相关），
  奇数步的 v2(3x+q) 分布（模型：P(e) = 2^-e）。
q = 1 是 Collatz；q = 5、7、-1（3x-1）都有非平凡循环，用来对照。
运行：python trajectory_stats.py [k=512] [starts=3000]
"""
import random
import sys

K = int(sys.argv[1]) if len(sys.argv) > 1 else 512
STARTS = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
WINDOWS = (16, 64)


def collect(q: int, seed: int):
    rng = random.Random(seed)
    zones = {z: {"n": 0, "one": 0, "p1": [0, 0], "p0": [0, 0], "p11": [0, 0],
                 "win": {w: [] for w in WINDOWS}, "v2": [0] * 8} for z in ("in", "out")}
    floor_ = 1 << (K // 4)
    for _ in range(STARTS):
        n = rng.getrandbits(K) | (1 << (K - 1)) | 1
        x, bits = n, []
        for t in range(3 * K):
            if x < floor_:
                break
            b = x & 1
            bits.append(b)
            if b:
                y = 3 * x + q
                e = (y & -y).bit_length() - 1
                zones["in" if t < K else "out"]["v2"][min(e, 7)] += 1
                x = y >> 1
            else:
                x >>= 1
        for z, lo, hi in (("in", 0, min(K, len(bits))), ("out", K, len(bits))):
            Z = zones[z]
            for t in range(lo, hi):
                b = bits[t]
                Z["n"] += 1; Z["one"] += b
                if t >= 1:
                    (Z["p1"] if bits[t - 1] else Z["p0"])[0] += b
                    (Z["p1"] if bits[t - 1] else Z["p0"])[1] += 1
                if t >= 2 and bits[t - 1] and bits[t - 2]:
                    Z["p11"][0] += b; Z["p11"][1] += 1
            for w in WINDOWS:
                for s in range(lo, hi - w + 1, w):
                    Z["win"][w].append(sum(bits[s:s + w]))
    return zones


def ratio(a):
    return a[0] / a[1] if a[1] else float("nan")


print(f"k = {K}, starts = {STARTS}；括号里是 i.i.d. 模型的值")
print("q    区域   步数      P(1)   P(1|1)  P(1|0)  P(1|11)  " + "  ".join(f"Var{w}/(w/4)" for w in WINDOWS)
      + "   v2=1,2,3 占奇数步比例 (0.5,0.25,0.125)")
for q in (1, 5, 7, -1):
    Z = collect(q, 12345 + q)
    for z in ("in", "out"):
        d = Z[z]
        if d["n"] == 0:
            continue
        vs = []
        for w in WINDOWS:
            arr = d["win"][w]
            if len(arr) > 1:
                m = sum(arr) / len(arr)
                vs.append(sum((a - m) ** 2 for a in arr) / (len(arr) - 1) / (w / 4))
            else:
                vs.append(float("nan"))
        tot = sum(d["v2"][1:]) or 1
        v2 = ",".join(f"{d['v2'][e] / tot:.4f}" for e in (1, 2, 3))
        print(f"{q:>3}  {'视界内' if z == 'in' else '视界外'}  {d['n']:>8}  {d['one'] / d['n']:.4f}  "
              f"{ratio(d['p1']):.4f}  {ratio(d['p0']):.4f}  {ratio(d['p11']):.4f}   "
              + "   ".join(f"{v:.3f}" for v in vs) + f"     {v2}")
