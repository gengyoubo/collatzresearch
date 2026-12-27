"""Direct check of the VIII doubling depth: run VII eq.(13) on the FIXED LLL basis U (computed at M0)
at moduli 2^t M0, t = 0,1,2,..., and record the first t at which some row has I_c cap Z empty.
Compare with v_2(g_u). No model involved.
Run: python -B viii_scan.py 27 17 2 2 4 2          (exhaustive)
     python -B viii_scan.py 65 41 4 3 6 3 20000    (sampled)
"""
import math
import random
import sys
from fractions import Fraction

sys.path.append(r"C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\research_notes\纯对数动力学")
from verify_common_height import lll_reduce  # noqa: E402
from sieve_budget import crt_residue, exact_ell, anchored_words  # noqa: E402
from sieve_sample import sample_word, anchor, select  # noqa: E402
from viii_depth import numerators, v_p  # noqa: E402

L2 = math.log(2.0)
L3 = math.log(3.0)
TMAX = 24


def row_excludes(c0, cs, alphas_frac, gammas_frac, epsilons, m0_lo, m0_hi):
    delta_c = sum(c * a for c, a in zip(cs, alphas_frac)) - c0
    gamma_sum = sum(c * gm for c, gm in zip(cs, gammas_frac))
    lo_eps = sum(c * ep for c, ep in zip(cs, epsilons) if c < 0)
    hi_eps = sum(c * ep for c, ep in zip(cs, epsilons) if c > 0)
    dc = float(delta_c)
    gs = float(gamma_sum)
    I_lo = lo_eps + gs + min(dc * m0_lo, dc * m0_hi)
    I_hi = hi_eps + gs + max(dc * m0_lo, dc * m0_hi)
    return math.ceil(I_lo + 1e-12) > math.floor(I_hi - 1e-12)


def scan(S, R, g, f, h, d, sep, m_circ, ell, e_lam):
    G = [0] * R
    for i in range(1, R):
        G[i] = G[i - 1] + g[i - 1]
    z = [i * S - R * G[i] for i in range(R)]
    order = sorted(range(R), key=lambda i: z[i])
    sel = select(order, R, d, sep)
    if len(sel) < d:
        return None
    N, Q = numerators(S, R, g)
    M0 = (2 ** f) * (3 ** h)
    # basis at M0 (VIII: U independent of M when all phases share M)
    r0 = crt_residue(g, 0, f, h)[0]
    B0 = ((ell - r0) / M0 - (m_circ - r0) / M0) / 2.0
    alphas_frac = [Fraction(3 ** j, 2 ** G[j]) for j in sel]
    alphas = [float(a) for a in alphas_frac]
    eps0 = [(e_lam - 1.0) * a * ell / M0 for a in alphas]
    n = d + 1
    basis = [[0.0] * n for _ in range(n)]
    basis[0][0] = -2.0 * B0
    for t in range(1, n):
        basis[t][0] = 2.0 * B0 * alphas[t - 1]
        basis[t][t] = eps0[t - 1]
    _, U = lll_reduce(basis)
    rows = [(row[0], row[1:]) for row in U if any(x != 0 for x in row[1:])]
    # g_u at M0
    phases = [0] + sel
    r = [crt_residue(g, j, f, h)[0] for j in phases]
    A = [(N[j] - Q * rj) // M0 for j, rj in zip(phases, r)]
    gu = 0
    for c0, cs in rows:
        u = (sum(c * a for c, a in zip(cs, A[1:])) - c0 * A[0]) % Q
        if u > Q // 2:
            u -= Q
        gu = math.gcd(gu, u)
    # direct doubling scan
    depth = None
    for t in range(TMAX + 1):
        ft = f + t
        M = (2 ** ft) * (3 ** h)
        r0t = crt_residue(g, 0, ft, h)[0]
        m0_lo = (m_circ - r0t) / M
        m0_hi = (ell - r0t) / M
        rj = [crt_residue(g, j, ft, h)[0] for j in sel]
        gammas = [(a * r0t - x) / M for a, x in zip(alphas_frac, rj)]
        epsilons = [(e_lam - 1.0) * a * ell / M for a in alphas]
        if any(row_excludes(c0, cs, alphas_frac, gammas, epsilons, m0_lo, m0_hi) for c0, cs in rows):
            depth = t
            break
    return depth, v_p(gu, 2) if gu else None


def main():
    S, R, f, h, d, sep = map(int, sys.argv[1:7])
    Ns = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    lam = S * L2 - R * L3
    e_lam = math.exp(lam)
    m_circ = (1.0 - (2.0 / 3.0) ** R) / (e_lam - 1.0)
    ell = (1.0 + lam) * (1.0 + L2 / R) * R / (6.0 * L2 * lam) if S > 400 else exact_ell(S, R)
    if Ns:
        random.seed(2765)
        words = (anchor(S, R, sample_word(S, R)) for _ in range(Ns))
    else:
        words = (list(w) for w in anchored_words(S, R))
    hist = {}
    joint = {}
    worst = []
    tot = 0
    for g in words:
        out = scan(S, R, g, f, h, d, sep, m_circ, ell, e_lam)
        if out is None:
            continue
        dep, v2 = out
        tot += 1
        key = dep if dep is not None else f">{TMAX}"
        hist[key] = hist.get(key, 0) + 1
        if dep is not None and dep > 0 and v2 is not None:
            joint[dep - v2] = joint.get(dep - v2, 0) + 1
        if dep is None or (worst and dep >= worst[0][0]) or not worst:
            worst.append((dep if dep is not None else 10 ** 6, v2, g))
            worst.sort(key=lambda x: -x[0])
            worst = worst[:3]
    lc = math.log2(math.comb(S - 1, R - 1)) - math.log2(R)
    print(f"(S,R)=({S},{R}) M0=2^{f}3^{h} d={d} sep>={sep} n={d+1} words={tot} log2(#classes)={lc:.2f}")
    print("  exclusion depth t (first doubling with I_c cap Z empty on some row):")
    for k in sorted(hist, key=lambda x: (isinstance(x, str), x)):
        print(f"    t={k}: {hist[k]}")
    print("  depth - v2(g_u) among words needing >=1 doubling:", dict(sorted(joint.items())))
    for dep, v2, g in worst[:2]:
        print(f"  deepest: depth={dep} v2(g_u)={v2} gaps={','.join(map(str, g))}")


if __name__ == "__main__":
    main()
