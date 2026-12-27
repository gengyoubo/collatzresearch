"""VIII doubling depth = v_2(g_u) + O(1): distribution over words vs the geometric model.

For each word: reference = global minimum, d separated low phases (sep >= sep), n = d+1,
LLL dual basis U at modulus M0 (VIII §1: U does not depend on M), exact numerators N_j and Q,
A_j = (N_j - Q r_j)/M0, B = U A (signed as in VIII §2), u = centered(B mod Q), g_u = gcd(u).
VIII Thm 2: surviving all doublings 2^t M0 (t<=T) on all n rows forces 2^T | g_u, and Thm 1
excludes by t <= v_2(u_i)+1 on any row, so the exclusion depth is v_2(g_u) + {0,1}.
Model: u_i independent and uniform => P(v_2(g_u) >= a) = 2^{-n a}, P(v_3(g_u) >= b) = 3^{-n b}.
Run:  python -B viii_depth.py 27 17 2 2 4 2      (S R f h d sep)   exhaustive
      python -B viii_depth.py 65 41 4 3 6 3 20000                   sampled
"""
import math
import random
import sys
from fractions import Fraction

sys.path.append(r"C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\research_notes\纯对数动力学")
from verify_common_height import lll_reduce  # noqa: E402  (read-only import)
from sieve_budget import crt_residue, exact_ell, anchored_words  # noqa: E402
from sieve_sample import sample_word, anchor, select  # noqa: E402

L2 = math.log(2.0)
L3 = math.log(3.0)


def v_p(x, p):
    if x == 0:
        return 10 ** 9
    x = abs(x)
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def numerators(S, R, g):
    """N_j for every odd-step phase j and the common reduced denominator Q."""
    D = 2 ** S - 3 ** R
    cs = []
    for j in range(R):
        rot = g[j:] + g[:j]
        c = 0
        G = 0
        for k in range(R):
            c += 3 ** (R - 1 - k) * (2 ** G)
            G += rot[k]
        cs.append(c)
    gg = math.gcd(cs[0], D)
    Q = D // gg
    N = [c // gg for c in cs]
    for c in cs:
        assert math.gcd(c, D) == gg
    return N, Q


def depth_one(S, R, g, f, h, d, sep, m_circ, ell, e_lam):
    G = [0] * R
    for i in range(1, R):
        G[i] = G[i - 1] + g[i - 1]
    z = [i * S - R * G[i] for i in range(R)]
    order = sorted(range(R), key=lambda i: z[i])
    assert order[0] == 0
    sel = select(order, R, d, sep)
    if len(sel) < d:
        return None
    M0 = (2 ** f) * (3 ** h)
    N, Q = numerators(S, R, g)
    if Q == 1:
        return "cycle"
    phases = [0] + sel
    r = [crt_residue(g, j, f, h)[0] for j in phases]
    # consistency: Q r_j == N_j (mod M0)  <=>  x_j == r_j in Z_(6)/M0
    for j, rj in zip(phases, r):
        assert (Q * rj - N[j]) % M0 == 0, "residue semantics mismatch"
    A = [(N[j] - Q * rj) // M0 for j, rj in zip(phases, r)]
    r0 = r[0]
    B0 = ((ell - r0) / M0 - (m_circ - r0) / M0) / 2.0
    alphas = [float(Fraction(3 ** j, 2 ** G[j])) for j in sel]
    eps = [(e_lam - 1.0) * a * ell / M0 for a in alphas]
    n = d + 1
    basis = [[0.0] * n for _ in range(n)]
    basis[0][0] = -2.0 * B0
    for t in range(1, n):
        basis[t][0] = 2.0 * B0 * alphas[t - 1]
        basis[t][t] = eps[t - 1]
    _, U = lll_reduce(basis)
    us = []
    for row in U:
        c0, cs = row[0], row[1:]
        Bi = sum(c * a for c, a in zip(cs, A[1:])) - c0 * A[0]
        u = Bi % Q
        if u > Q // 2:
            u -= Q
        us.append(u)
    gu = 0
    for u in us:
        gu = math.gcd(gu, u)
    assert math.gcd(gu, Q) == 1  # VIII Prop. 1
    return v_p(gu, 2), v_p(gu, 3)


def main():
    S, R, f, h, d, sep = map(int, sys.argv[1:7])
    N_samp = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    lam = S * L2 - R * L3
    e_lam = math.exp(lam)
    m_circ = (1.0 - (2.0 / 3.0) ** R) / (e_lam - 1.0)
    ell = exact_ell(S, R)
    n = d + 1
    if N_samp:
        random.seed(2765)
        words = (anchor(S, R, sample_word(S, R)) for _ in range(N_samp))
        mode = f"sampled {N_samp}"
    else:
        words = (list(w) for w in anchored_words(S, R))
        mode = "exhaustive"
    h2 = {}
    h3 = {}
    tot = 0
    skipped = 0
    for g in words:
        out = depth_one(S, R, g, f, h, d, sep, m_circ, ell, e_lam)
        if out is None or out == "cycle":
            skipped += 1
            continue
        a, b = out
        h2[a] = h2.get(a, 0) + 1
        h3[b] = h3.get(b, 0) + 1
        tot += 1
    lc = math.log2(math.comb(S - 1, R - 1)) - math.log2(R)
    print(f"(S,R)=({S},{R}) M0=2^{f}3^{h}={2**f*3**h} d={d} sep>={sep} n={n} {mode}: "
          f"words={tot} skipped={skipped}  log2(#classes)={lc:.2f}")
    print("  a   #(v2(g_u)>=a)   model 2^(-n a)*words")
    for a in range(0, max(h2) + 2):
        ge = sum(v for k, v in h2.items() if k >= a)
        print(f"  {a:2d} {ge:14d} {tot * 2.0 ** (-n * a):18.2f}")
    print("  b   #(v3(g_u)>=b)   model 3^(-n b)*words")
    for b in range(0, max(h3) + 2):
        ge = sum(v for k, v in h3.items() if k >= b)
        print(f"  {b:2d} {ge:14d} {tot * 3.0 ** (-n * b):18.2f}")
    print(f"  max v2 = {max(h2)}, model max over all classes ~ log2(#classes)/n = {lc / n:.2f}")


if __name__ == "__main__":
    main()
