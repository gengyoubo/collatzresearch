"""G9 的两个方向（G9-dichotomy.md）：整除时 p|G 的代数/偶然分类，非整除时 q = D/G 的分布。

1. 对 gcd(S,R)=1、S<=SMAX 的全部旋转类（按全部串计数再除以 S），对每个 p | D 且 p | G：
   n = ord_p(theta)；若 Phi_n | F 记为“代数”，否则为“偶然”。另核对引理：Phi_{p^k} 从不整除 F。
2. 统计 G = 1 的类数与 N * prod_{p|D}(1 - 1/p) 比较；最小的 q = D/G；q 不小于 D 的最小素因子。
3. 3x+q 循环（q < QMAX）中的长循环：给出 q 很小而 S 很大的非整除例子。
运行：python -B g9_dichotomy.py
"""
import math
from itertools import combinations
from sympy import factorint, cyclotomic_poly, Poly, symbols, totient, isprime
from g9_check import theta_mod, gap_set, canon
from g3_negation_check import cycles_3xq

X = symbols("X")
SMAX = 24


def F_coeffs(w, S, R):
    E = gap_set(w, S, R)
    co = {0: 1}
    for j in E:
        co[j + 1] = co.get(j + 1, 0) + 1
        co[j] = co.get(j, 0) - 1
    return {k: v for k, v in co.items() if v}


def phi_divides(co, n, cache={}):
    d = max(co)
    if int(totient(n)) > d:
        return False
    key = n
    if key not in cache:
        cache[key] = Poly(cyclotomic_poly(n, X), X)
    Fp = Poly(sum(v * X ** k for k, v in co.items()), X)
    return Fp.rem(cache[key]).is_zero


def part1_2():
    print(f"{'S':>3} {'R':>3} {'D':>9} {'类数':>7} {'G=1':>7} {'期望':>8} {'最小q':>8} {'D最小素因子':>11} {'代数':>5} {'偶然':>6}")
    lemma_ok = True
    tot_alg = tot_acc = 0
    for S in range(8, SMAX + 1):
        for R in range(S // 2 + 1, S):
            if 3 ** R >= 2 ** S or math.gcd(S, R) != 1:
                continue
            D = 2 ** S - 3 ** R
            fD = factorint(D)
            th = theta_mod(S, R, D)
            order = {}
            for p in fD:
                n, t = 1, th % p
                while t != 1:
                    t = t * (th % p) % p
                    n += 1
                order[p] = n
            N = math.comb(S, R) // S
            g1 = 0
            minq = D
            alg = acc = 0
            done = set()
            for pos in combinations(range(S), R):
                c = 0
                for j, q in enumerate(pos):
                    c += 2 ** q * 3 ** (R - 1 - j)
                G = math.gcd(D, c)
                if G == 1:
                    g1 += 1
                    continue
                minq = min(minq, D // G)
                w = [0] * S
                for q in pos:
                    w[q] = 1
                k = canon(w)
                if k in done:
                    continue
                done.add(k)
                co = F_coeffs(list(k), S, R)
                for p in fD:
                    if G % p:
                        continue
                    n = order[p]
                    if phi_divides(co, n):
                        alg += 1
                    else:
                        acc += 1
                # 引理：Phi_{l^k} 不整除 F
                for l in (2, 3, 5, 7):
                    for kk in (1, 2):
                        if phi_divides(co, l ** kk):
                            lemma_ok = False
            g1 //= S
            exp = N
            for p in fD:
                exp *= (1 - 1 / p)
            tot_alg += alg
            tot_acc += acc
            print(f"{S:>3} {R:>3} {D:>9} {N:>7} {g1:>7} {exp:>8.1f} {minq:>8} {min(fD):>11} {alg:>5} {acc:>6}")
    print(f"p|G 事件：代数 {tot_alg}，偶然 {tot_acc}；引理 Phi_(l^k) 不整除 F：{'成立' if lemma_ok else '失败'}")


def part3(QMAX=400, NMAX=20000):
    best = {}
    for q in range(5, QMAX, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, NMAX):
            if math.gcd(math.gcd(*cyc), q) != 1:
                continue
            S = len(cyc)
            R = sum(v & 1 for v in cyc)
            if R < 5:
                continue
            D = 2 ** S - 3 ** R
            ratio = math.log(q) / math.log(D)
            if q not in best or S > best[q][0]:
                best[q] = (S, R, ratio)
    rows = sorted(best.items(), key=lambda kv: kv[1][2])[:12]
    print("\n非整除但最接近整除：3x+q 循环给出 G >= D/q（按 ln q / ln D 升序）")
    print(f"{'q':>5} {'S':>5} {'R':>5} {'ln q/ln D':>10}")
    for q, (S, R, r) in rows:
        print(f"{q:>5} {S:>5} {R:>5} {r:>10.4f}")


if __name__ == "__main__":
    part1_2()
    part3()
