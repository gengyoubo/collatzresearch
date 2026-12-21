"""G2-GCD.md 的复核。`python -B g2_gcd.py`，只用整数与有理数运算。

两件事：
1. Aurifeuillean 串族。对它，G2-Levin.md (1) 式的分块公因式 A* = 1，而 gcd 约为 |D|^(1/4)。
   并且这不是切口或状态归一化能补救的：A* 在该定义下只能是若干 Phi_d(a,b) 之积，
   而真正的公因子 L = 2^s + 3*2^(h+1) + 9 是 Phi_4(a,b) = 2^(2s) + 81 的真因子，
   另一半 M = 2^s - 3*2^(h+1) + 9 不整除 c。故任何 Phi 之积都够不到 L。
2. 计数因子 c 不能去掉：gcd(S,R) = 1（故 A* = 1）的整圈样本里，
   不带计数时所需常数按 2^(1.8R) 增长，带计数时有界。
"""
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt


def mobius(n):
    r = 1
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
    return -r if n > 1 else r


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def phi_hom(d, X, Y):
    """齐次分圆多项式 Phi_d(X,Y) = prod_{e|d} (X^e - Y^e)^mu(d/e) 的绝对值。"""
    num, den = 1, 1
    for e in divisors(d):
        m = mobius(d // e)
        if m == 1:
            num *= X**e - Y**e
        elif m == -1:
            den *= X**e - Y**e
    assert num % den == 0
    return abs(num // den)


def wrem(bits):
    """整圈分子 c = sum_j 2^{s_j} 3^{R-1-j}。"""
    R = sum(bits)
    c, j = 0, 0
    for p, b in enumerate(bits):
        if b:
            c += (3 ** (R - 1 - j)) << p
            j += 1
    return c


def is_primitive(bits):
    S = len(bits)
    return all(bits != bits[S // q:] + bits[:S // q]
               for q in divisors(S) if q > 1 and all(q % t for t in range(2, q)))


# ---------------------------------------------------------------- 1. Aurifeuillean

def aurif_bits(s):
    """s 为奇数，h = (s-1)/2。四块，各长 s、重 2，1 的位置依次为
    {0,h+1}, {1,h+1}, {0,h}, {0,h}。"""
    h = (s - 1) // 2
    blocks = [(0, h + 1), (1, h + 1), (0, h), (0, h)]
    bits = [0] * (4 * s)
    for i, (e1, e2) in enumerate(blocks):
        bits[i * s + e1] = 1
        bits[i * s + e2] = 1
    return bits


def block_numerators(bits, g):
    """按时间等分为 g 块，返回各块分子 C_i，满足 c = sum_i C_i a^i b^{g-1-i}。"""
    S, R = len(bits), sum(bits)
    L, r = S // g, R // g
    out = []
    for i in range(g):
        Ci, f = 0, 0
        for e in range(L):
            if bits[i * L + e]:
                Ci += (3 ** (r - 1 - f)) << e
                f += 1
        assert f == r, "各块重量必须相同"
        out.append(Ci)
    return out


def best_cyclotomic_order(C, g, a, b, state_range=range(-1, 2)):
    """对所有状态向量 t（分量取自 state_range），令 Chat_i = C_i - b t_i + a t_{i+1}，
    求 (1) 式给出的最大 A*。返回 (最大 A*, 命中的 d 集合)。"""
    best, bestd = 1, []
    for t in product(state_range, repeat=g):
        Ch = [C[i] - b * t[i] + a * t[(i + 1) % g] for i in range(g)]
        A, ds = 1, []
        for d in divisors(g):
            if d == 1:
                continue
            # Phi_d | Chat(Z) 等价于：对每个本原 d 次频率，离散傅里叶系数为零。
            # 用 Z[x]/(Phi_d) 上的整系数运算判零。
            if dft_vanishes(Ch, g, d):
                A *= phi_hom(d, a, b)
                ds.append(d)
        if A > best:
            best, bestd = A, ds
    return best, bestd


def cyclotomic_poly(d):
    """Phi_d(x) 的整系数列表，低次在前。"""
    num = [-1] + [0] * (d - 1) + [1]          # x^d - 1
    for e in divisors(d):
        if e < d:
            num = poly_divmod(num, cyclotomic_poly(e))[0]
    return num


def poly_divmod(u, v):
    u = u[:]
    q = [0] * max(1, len(u) - len(v) + 1)
    while len(u) >= len(v) and any(u):
        while u and u[-1] == 0:
            u.pop()
        if len(u) < len(v):
            break
        k = len(u) - len(v)
        f = Fraction(u[-1], v[-1])
        q[k] = f
        for i, vi in enumerate(v):
            u[k + i] -= f * vi
        u.pop()
    return q, u


def dft_vanishes(C, g, d):
    """sum_i C_i z^i = 0 是否对某个（等价地所有）本原 d 次单位根 z 成立：
    把 sum C_i z^i 在 Z[x]/Phi_d(x) 里算出来，看是否为零。"""
    phi = cyclotomic_poly(d)
    deg = len(phi) - 1
    acc = [0] * deg
    for i, Ci in enumerate(C):
        # x^(i mod d) 约化
        e = i % d
        term = [0] * (e + 1)
        term[e] = Ci
        _, rem = poly_divmod(term, phi)
        for k, v in enumerate(rem):
            acc[k] += v
    return all(v == 0 for v in acc)


def report_aurif(s):
    bits = aurif_bits(s)
    S, R = len(bits), sum(bits)
    g = gcd(S, R)
    a, b = 2 ** (S // g), 3 ** (R // g)
    D = 2**S - 3**R
    c = wrem(bits)
    G = gcd(c, D)
    h = (s - 1) // 2
    L = 2**s + 3 * 2 ** (h + 1) + 9
    M = 2**s - 3 * 2 ** (h + 1) + 9
    assert L * M == phi_hom(4, a, b) == 2 ** (2 * s) + 81
    assert c % L == 0 and D % L == 0
    C = block_numerators(bits, g)
    assert sum(C[i] * a**i * b ** (g - 1 - i) for i in range(g)) == c
    A0, _ = best_cyclotomic_order(C, g, a, b, range(0, 1))      # 不允许状态
    A1, ds = best_cyclotomic_order(C, g, a, b, range(-1, 2))    # 允许状态 -1,0,1
    print(f"s={s:3d} S={S:4d} R={R} g={g} 本原={is_primitive(bits)}  "
          f"A*(无状态)={A0} A*(带状态)={A1}{ds if ds else ''}  "
          f"gcd={G}  L={L}  M|c? {c % M == 0}  gcd/L={G // L}")
    return S, G, L


print("=== 1. Aurifeuillean 串族：分块/分圆定义给不出这个公因子 ===")
for s in [5, 7, 9, 11, 13, 15]:
    report_aurif(s)
print("Phi_d(a,b) 可能的取值（s=5）：", end=" ")
bb = aurif_bits(5)
aa, b5 = 2 ** (len(bb) // 4), 9
print({d: phi_hom(d, aa, b5) for d in divisors(4)}, "→ 真 gcd = 65，只能是 1105 的真因子")
print()


# ---------------------------------------------------------------- 2. 计数因子不能去掉

def prim_necklaces(S, R):
    g = gcd(S, R)
    return sum(mobius(d) * comb(S // d, R // d) for d in divisors(g)) // S


def lg(n):
    n = abs(n)
    k = n.bit_length()
    return float(k - 60) + __import__("math").log2(n >> (k - 60)) if k > 60 else __import__("math").log2(n)


print("=== 2. Aurifeuillean 族的多项式恒等式（D4 能看到这个公因子）===")


def pmul(u, v):
    w = [0] * (len(u) + len(v) - 1)
    for i, ui in enumerate(u):
        for j, vj in enumerate(v):
            w[i + j] += ui * vj
    return w


def aurif_c_poly(s):
    """以 T = 2^h 为变量，c 作为 T 的多项式（低次在前）。"""
    h = (s - 1) // 2
    assert s == 2 * h + 1
    C = [[3, 2], [6, 2], [3, 1], [3, 1]]        # C_i = 常数 + 系数*T
    A, B, out = [0, 0, 2], [9], [0]              # a = 2T^2, b = 9
    for i in range(4):
        term = C[i]
        for _ in range(i):
            term = pmul(term, A)
        for _ in range(3 - i):
            term = pmul(term, B)
        out = [x + y for x, y in zip(out + [0] * len(term), term + [0] * len(out))][:max(len(out), len(term))]
    return out


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


D_poly = trim([-6561] + [0] * 7 + [16])          # 16T^8 - 6561
facs = [[-9, 0, 2], [9, 0, 2], [9, 6, 2], [9, -6, 2]]
prod = [1]
for f in facs:
    prod = pmul(prod, f)
assert trim(prod) == D_poly, (prod, D_poly)
print("  16T^8 - 6561 = (2T^2-9)(2T^2+9)(2T^2+6T+9)(2T^2-6T+9)  ✓")
cp = trim(aurif_c_poly(5))
q = pmul([9, 6, 2], trim([243, 0, 54, 0, 0, 4]))
assert trim(q) == cp, (q, cp)
print("  c(T) = (2T^2+6T+9)(4T^5+54T^2+243)  ✓（与 s 无关的多项式恒等式）")
for s in [5, 7, 9, 11, 13, 15]:
    h = (s - 1) // 2
    T = 2**h
    assert sum(co * T**k for k, co in enumerate(aurif_c_poly(s))) == wrem(aurif_bits(s))
print("  代入 T = 2^h 后与逐位算出的 c 一致  ✓")
print()

print("=== 3. m 段 1 的串，c 恰是 2m 个单项式之和 ===")


def c_by_runs(bits):
    S, R = len(bits), sum(bits)
    terms, j, p = [], 0, 0
    while p < S:
        if bits[p] and (p == 0 or not bits[p - 1]):
            k = 0
            while p + k < S and bits[p + k]:
                k += 1
            base = 3 ** (R - j - k) * 2**p
            terms += [base * 3**k, -base * 2**k]
            j += k
            p += k
        else:
            p += 1
    return sum(terms), len(terms)


def find_cycles(qmax=2000, xmax=6000):
    """枚举 3x+q 的整圈，q 奇且与 3 互素。按最小元去重，返回 (q, x0, S, R)。"""
    out = []
    for q in range(1, qmax, 2):
        if q % 3 == 0:
            continue
        seen = set()
        for start in range(1, xmax, 2):
            if start in seen:
                continue
            path, x = {}, start
            while x not in path and x not in seen and x <= 4 * xmax * q:
                path[x] = len(path)
                x = (3 * x + q) // 2 if x & 1 else x // 2
            if x in path:                       # 找到一个圈
                cyc = [y for y, k in path.items() if k >= path[x]]
                lo = min(cyc)
                if lo not in seen:
                    S = len(cyc)
                    R = sum(1 for y in cyc if y & 1)
                    out.append((q, lo, S, R))
                seen.update(cyc)
            seen.update(path)
    return out


print("=== 4. gcd(S,R)=1 的整圈样本：不带计数项就没有统一常数 ===")
if True:
    EPS = 0.05
    rows, runs_ok, runs_n = [], 0, 0
    for q, x0, S, R in find_cycles():
        if True:
            bits, x = [], x0
            for _ in range(S):
                bits.append(x & 1)
                x = (3 * x + q) // 2 if x & 1 else x // 2
            assert x == x0
            if bits[0] and bits[-1]:                 # 段跨首尾时先旋转
                r0 = bits.index(0)
                bits = bits[r0:] + bits[:r0]
            m = sum(1 for i in range(S) if bits[i] and not bits[i - 1])
            v, nt = c_by_runs(bits)
            runs_n += 1
            runs_ok += (v == wrem(bits) and nt == 2 * m)
            if gcd(S, R) != 1 or R < 2:
                continue
            x, c = x0, 0
            for k in range(S):
                if x & 1:
                    c = 3 * c + (1 << k)
                    x = (3 * x + q) // 2
                else:
                    x //= 2
            D = 2**S - 3**R
            if D <= 0:
                continue
            G = gcd(c, D)
            rows.append((R, S, q, x0, lg(G) - EPS * lg(D),
                         lg(G) - lg(prim_necklaces(S, R)) - EPS * lg(D)))
    print(f"  闭形式核对：{runs_n} 个环，通过 {runs_ok} 个")
    print(f"  {len(rows)} 个 gcd(S,R)=1 的环，eps={EPS}")
    print(f"  {'R 区间':>12} {'个数':>5} {'max log2 K(无计数)':>20} {'/R':>7} {'max log2 K(带计数)':>20}")
    for lo, hi in [(2, 20), (20, 50), (50, 100), (100, 200), (200, 400)]:
        sel = [r for r in rows if lo <= r[0] < hi]
        if sel:
            print(f"  {f'[{lo},{hi})':>12} {len(sel):5d} {max(r[4] for r in sel):20.1f} "
                  f"{max(r[4] / r[0] for r in sel):7.2f} {max(r[5] for r in sel):20.1f}")
