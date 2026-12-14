"""G9.A / G9.B / G9.C 的数值核对，见 G9-ABC.md。

0. 滤子子集和：gcd(S,R)=1 时 G = gcd(D, 2^{b+1} - 2 - sum_{j in U} theta^j)，
   U = Gamma \\ <R,b> 是 <R,b> 缺口偏序的上集；整数写法
   Y = (2^{b+1}-2) 3^{R-1} - sum_{(x,y) in U} 2^{x+y} 3^{R-1-y}，gcd(D,Y) = G。
A. 范数证书：rad(G) | Res(F, 2X^b - 3) != 0，且 ln|Res| <= d ln3 + b ln T（T 为 F 的非零项数）。
   另统计 D 是否有大素数 P（ln P > 0.504 S）。
B. 折叠同余的联立：两个小素数同时整除 G 的类数与 N/(p1 p2) 比较。
C. 非互质参数：g = gcd(S,R) > 1 时扭曲桥 c == t^{s(R-1)} sum_j zeta^{e_j} t^{h'_j} (mod D)。
运行：python -B g9abc_check.py
"""
import math
from itertools import combinations
from sympy import Poly, symbols, factorint, primerange
from g9_check import theta_mod, gap_set, c_of, canon, ext_gcd

X = symbols("X")
LOG2_3 = math.log2(3)


def classes(S, R):
    seen = set()
    for pos in combinations(range(S), R):
        w = [0] * S
        for q in pos:
            w[q] = 1
        k = canon(w)
        if k not in seen:
            seen.add(k)
            yield list(k)


def semigroup_gaps(R, b):
    top = (R - 1) * (b - 1)
    rep = set()
    for x in range(top // R + 2):
        for y in range(top // b + 2):
            rep.add(x * R + y * b)
    return [j for j in range(top) if j not in rep]


def rad(n):
    r = 1
    for p in factorint(n):
        r *= p
    return r


def part0_and_A(Smax=18):
    ok0 = okA = True
    n = 0
    bound_hits = 0
    for S in range(6, Smax + 1):
        for R in range(S // 2 + 1, S):
            if 3 ** R >= 2 ** S or math.gcd(S, R) != 1:
                continue
            b = S - R
            D = 2 ** S - 3 ** R
            th = theta_mod(S, R, D)
            gaps0 = semigroup_gaps(R, b)
            coords = {}
            for j in gaps0:
                x = next(x for x in range(b) if (x * R - j) % b == 0)
                coords[j] = (x, (x * R - j) // b)
            g2 = Poly(2 * X ** b - 3, X)
            for w in classes(S, R):
                n += 1
                G = math.gcd(D, c_of(w, R))
                E = set(gap_set(w, S, R))
                U = [j for j in gaps0 if j not in E]
                assert len(E) + len(U) == len(gaps0) and E <= set(gaps0)
                val = (2 ** (b + 1) - 2 - sum(pow(th, j, D) for j in U)) % D
                Y = (2 ** (b + 1) - 2) * 3 ** (R - 1) - sum(
                    2 ** (coords[j][0] + coords[j][1]) * 3 ** (R - 1 - coords[j][1]) for j in U)
                if math.gcd(D, val) != G or math.gcd(D, Y) != G:
                    ok0 = False
                # F = 1 + (X-1) sum_E X^j
                coeff = {0: 1}
                for j in E:
                    coeff[j + 1] = coeff.get(j + 1, 0) + 1
                    coeff[j] = coeff.get(j, 0) - 1
                coeff = {k: v for k, v in coeff.items() if v}
                d = max(coeff)
                T = len(coeff)
                Fp = Poly(sum(v * X ** k for k, v in coeff.items()), X)
                res = int(Fp.resultant(g2))
                if res == 0 or res % rad(G) != 0:
                    okA = False
                if math.log(abs(res)) > d * math.log(3) + b * math.log(T) + 1e-9:
                    okA = False
                if d * math.log(3) + b * math.log(T) < S * math.log(2):
                    bound_hits += 1
    print(f"[0] 滤子子集和公式（{n} 个旋转类，S<={Smax}）：{'全部一致' if ok0 else '有不一致'}")
    print(f"[A] rad(G) | Res(F,2X^b-3) != 0 且 ln|Res| <= d ln3 + b ln T：{'全部成立' if okA else '有失败'}；"
          f"其中范数上界 < S ln2 的类 {bound_hits} 个")


def big_prime_stats(Smax=110):
    tot = big = 0
    for S in range(12, Smax + 1):
        R = int(S / LOG2_3)
        if 2 * R <= S or 3 ** R >= 2 ** S:
            continue
        D = 2 ** S - 3 ** R
        P = max(factorint(D))
        tot += 1
        if math.log(P) > 0.504 * S:
            big += 1
    print(f"[A] R = floor(S/log2 3)，12<=S<={Smax}：D 有大素数（ln P > 0.504 S）的参数 {big}/{tot}；"
          f"Dickman 型预测约 0.32")


def part_B(Smax=23, PMAX=10 ** 4):
    rows = []
    for S in range(10, Smax + 1):
        for R in range(S // 2 + 1, S):
            if 3 ** R >= 2 ** S or math.gcd(S, R) != 1:
                continue
            D = 2 ** S - 3 ** R
            ps = [p for p in factorint(D, limit=PMAX) if p <= PMAX]
            if len(ps) < 2:
                continue
            cnt = {p: 0 for p in ps}
            pair = {}
            N = 0
            for pos in combinations(range(S), R):  # 全部串，每类恰计 S 次
                c = 0
                for j, q in enumerate(pos):
                    c += 2 ** q * 3 ** (R - 1 - j)
                N += 1
                hit = [p for p in ps if c % p == 0]
                for p in hit:
                    cnt[p] += 1
                for i in range(len(hit)):
                    for k in range(i + 1, len(hit)):
                        key = (hit[i], hit[k])
                        pair[key] = pair.get(key, 0) + 1
            for i in range(len(ps)):
                for k in range(i + 1, len(ps)):
                    p1, p2 = ps[i], ps[k]
                    obs = pair.get((p1, p2), 0) / S
                    rows.append((S, R, p1, p2, N // S, cnt[p1] / S, cnt[p2] / S, obs, N / S / (p1 * p2)))
    print("[B] 两个小素数同时整除 G：")
    print(f"  {'S':>3} {'R':>3} {'p1':>5} {'p2':>5} {'类数':>7} {'p1|G':>7} {'p2|G':>7} {'p1p2|G':>7} {'N/(p1p2)':>9}")
    for r in rows:
        print(f"  {r[0]:>3} {r[1]:>3} {r[2]:>5} {r[3]:>5} {r[4]:>7} {r[5]:>7.0f} {r[6]:>7.0f} {r[7]:>7.0f} {r[8]:>9.1f}")


def part_C(Smax=22):
    ok = True
    n = 0
    stats = []
    for S in range(6, Smax + 1):
        for R in range(S // 2 + 1, S):
            g = math.gcd(S, R)
            if 3 ** R >= 2 ** S or g == 1:
                continue
            s, r = S // g, R // g
            D = 2 ** S - 3 ** R
            D1 = 2 ** s - 3 ** r
            zeta = pow(2, s, D) * pow(3, -r, D) % D
            # a s - b0 r = -1
            _, x, y = ext_gcd(s, r)          # x s + y r = 1
            a, b0 = -x, y                     # a s - b0 r = -x s - y r = -1
            _, u1, v1 = ext_gcd(r, s)         # u1 r + v1 s = 1
            t = pow(2 * pow(zeta, a, D), u1, D) * pow(3 * pow(zeta, b0, D), v1, D) % D
            assert pow(zeta, g, D) == 1
            assert pow(t, r, D) == 2 * pow(zeta, a, D) % D
            assert pow(t, s, D) == 3 * pow(zeta, b0, D) % D
            full = d1hits = cls = 0
            for pos in combinations(range(S), R):
                c = 0
                tw = 0
                for j, q in enumerate(pos):
                    c += 2 ** q * 3 ** (R - 1 - j)
                    h = r * q - s * j
                    e = -(a * q + b0 * (R - 1 - j))
                    tw += pow(zeta, e % g, D) * pow(t, s * (R - 1) + h, D)
                n += 1
                cls += 1
                if (c - tw) % D:
                    ok = False
                if c % D == 0:
                    full += 1
                if c % D1 == 0:
                    d1hits += 1
            stats.append((S, R, g, D, D1, cls, d1hits, full))
    print(f"[C] 非互质参数的扭曲桥（{n} 个串）：{'全部一致' if ok else '有不一致'}")
    print(f"  {'S':>3} {'R':>3} {'g':>2} {'D':>9} {'D1=2^s-3^r':>11} {'串数':>8} {'D1|c':>7} {'期望':>8} {'D|c':>4}")
    for S, R, g, D, D1, cls, h1, full in stats:
        print(f"  {S:>3} {R:>3} {g:>2} {D:>9} {D1:>11} {cls:>8} {h1:>7} {cls / D1:>8.1f} {full:>4}")


if __name__ == "__main__":
    part0_and_A()
    big_prime_stats()
    part_B()
    part_C()
