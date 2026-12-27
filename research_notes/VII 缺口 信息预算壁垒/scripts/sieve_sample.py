"""Sampled version of sieve_budget.py for sizes too large to enumerate.

For each configuration:
  * runs the VII interval sieve (eq. 7) on N random rotation classes and counts survivors;
  * averages the model survival V(w) over the same sample;
  * reports E[V] and the implied number of surviving rotation classes = #classes * E[V].
Phase selection: the d lowest phases (z-order) other than the reference, with an optional
minimum cyclic separation, exactly as verify_common_height.find_dual_certificate does.
Run:  python -B sieve_sample.py
"""
import math
import random
import sys
from fractions import Fraction

sys.path.insert(0, __file__.rsplit('\\', 1)[0] if '\\' in __file__ else '.')
from sieve_budget import crt_residue, exact_ell, hit_prob, word_c_Q  # noqa: E402

L2 = math.log(2.0)
L3 = math.log(3.0)


def sample_word(S, R):
    cuts = sorted(random.sample(range(1, S), R - 1))
    return [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, R - 1)] + [S - cuts[-1]]


def anchor(S, R, g):
    G = [0] * R
    for i in range(1, R):
        G[i] = G[i - 1] + g[i - 1]
    z = [i * S - R * G[i] for i in range(R)]
    i0 = min(range(R), key=lambda i: z[i])
    return g[i0:] + g[:i0]


def select(order, R, d, sep):
    used = [order[0]]
    out = []
    for idx in order[1:]:
        if all(min((idx - u) % R, (u - idx) % R) >= sep for u in used):
            out.append(idx)
            used.append(idx)
            if len(out) == d:
                break
    return out


def evaluate(S, R, g, d, f, h, sep, m_circ, ell, e_lam):
    G = [0] * R
    for i in range(1, R):
        G[i] = G[i - 1] + g[i - 1]
    z = [i * S - R * G[i] for i in range(R)]
    order = sorted(range(R), key=lambda i: z[i])
    assert order[0] == 0
    M = (2 ** f) * (3 ** h)
    r0, _ = crt_residue(g, 0, f, h)
    ks = math.ceil((m_circ - r0) / M)
    ke = math.floor((ell - r0) / M)
    sel = select(order, R, d, sep)
    rhos = [float(Fraction(3 ** j, 2 ** G[j])) for j in sel]
    res = [crt_residue(g, j, f, h)[0] for j in sel]
    survived = False
    pred = 0.0
    for k in range(ks, ke + 1):
        x0 = r0 + k * M
        ok = True
        p = 1.0
        for rf, rj in zip(rhos, res):
            lo = x0 * rf
            hi = e_lam * x0 * rf
            if ok:
                a = math.ceil((lo - rj) / M - 1e-12)
                b = math.floor((hi - rj) / M + 1e-12)
                if a > b:
                    ok = False
            p *= hit_prob(lo, hi, f, h)
        pred += p
        if ok:
            survived = True
    return survived, min(1.0, pred), sel, rhos


def log2_classes(S, R):
    n = math.comb(S - 1, R - 1)
    assert math.gcd(S, R) == 1
    return math.log2(n) - math.log2(R)


def run(S, R, configs, N, seed=2765):
    lam = S * L2 - R * L3
    e_lam = math.exp(lam)
    m_circ = (1.0 - (2.0 / 3.0) ** R) / (e_lam - 1.0)
    ell = exact_ell(S, R)
    lc = log2_classes(S, R)
    print(f"\n(S,R)=({S},{R}) lam={lam:.6g} R*lam={R*lam:.4f} m_circ={m_circ:.2f} ell={ell:.2f} "
          f"log2(#rotation classes)={lc:.2f}  samples={N}")
    print(f"{'d':>3} {'sep':>3} {'f':>2} {'h':>2} {'M':>6} {'obs':>6} {'pred':>9} {'E[V]':>10} "
          f"{'log2 E[V]':>9} {'log2 #survivors':>15}")
    for (d, f, h, sep) in configs:
        random.seed(seed)
        obs = 0
        pred = 0.0
        logs = []
        for _ in range(N):
            g = anchor(S, R, sample_word(S, R))
            s, p, _, _ = evaluate(S, R, g, d, f, h, sep, m_circ, ell, e_lam)
            obs += s
            pred += p
            logs.append(p)
        EV = pred / N
        l2 = math.log2(EV) if EV > 0 else float('-inf')
        print(f"{d:3d} {sep:3d} {f:2d} {h:2d} {2**f*3**h:6d} {obs:6d} {pred:9.2f} {EV:10.3e} "
              f"{l2:9.2f} {lc + l2:15.2f}")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "65"):
        # validation configs (survival measurable) + VII's own reported configs
        run(65, 41, [
            (2, 2, 1, 1), (3, 2, 1, 1), (4, 2, 1, 1),
            (2, 2, 2, 1), (3, 2, 2, 1), (4, 2, 2, 1),
            (2, 4, 2, 1), (3, 4, 2, 1),
            (4, 4, 2, 1),            # VII top-5   at M=144 (reported 286/300 excluded)
            (9, 4, 2, 1),            # VII top-10  at M=144 (reported 300/300 excluded)
            (6, 4, 3, 3),            # VIII config d=6, sep>=3, M=432 (reported 300/300)
        ], N=20000)
    if which in ("all", "485"):
        run(485, 306, [
            (2, 7, 4, 5), (4, 7, 4, 5),
            (8, 6, 4, 5),            # VII LLL config d=8 sep>=5 M=5184  (reported 98/100)
            (8, 7, 4, 5),            # VII LLL config d=8 sep>=5 M=10368 (reported 100/100)
            (8, 7, 5, 5),            # M=31104 (reported 100/100)
        ], N=2000)
