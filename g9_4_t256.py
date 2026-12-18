"""Can product + neighbour residuals + duality give T <= S/256?  Numerical probe.

Experiments (floats are used only for reporting, never as proof):
  A. tau(w) of every word is a function of the word alone. Integer cycles of
     3x+q maps (q odd, 3 not | q) show what integer cycles look like.
  B. For words with tiny Delta the rational cycle c/D is large.  Round it into
     the q=1 residue classes and test whether it lies inside the relaxation
     (4); compare the dual bound (6) with tau(w)*S and S/256.
  C. Iterating the neighbour residual sweep: where does it converge?
"""
import math
import random
import sys
from fractions import Fraction as Q
from math import gcd, log

from g9_4_tails import affine, allowed, envelope

LN3 = log(3)


def heights(w):
    s, r = len(w), sum(w)
    g = gcd(s, r)
    m, rr = s // g, r // g
    h, c = [], 0
    for t, b in enumerate(w):
        h.append(m * c - rr * t)
        c += b
    return h, m


def log_T(h, m, z, n):
    """log of T(I), I=[z, z+m+n-1], computed stably."""
    top = z + m + n - 1
    logs = []
    for v in h:
        d = z - v if v < z else (v - top if v > top else 0)
        if d > 0:
            logs.append(2 * LN3 * d / m)
    if not logs:
        return -math.inf
    a = max(logs)
    return a + log(sum(math.exp(x - a) for x in logs))


def tau(w, nmax=None):
    """min over n <= m/225 (at least n=0) and z of T/S, returned as log."""
    h, m = heights(w)
    s = len(w)
    if nmax is None:
        nmax = m // 225
    best = math.inf
    for n in range(nmax + 1):
        lo, hi = min(h) - m - n + 1, max(h)
        while hi - lo > 2:  # T(z) is convex in z
            a, b = lo + (hi - lo) // 3, hi - (hi - lo) // 3
            if log_T(h, m, a, n) <= log_T(h, m, b, n):
                hi = b
            else:
                lo = a
        best = min(best, min(log_T(h, m, z, n) for z in range(lo, hi + 1)))
    return best - log(s)  # log tau


def christoffel(s, r):
    return tuple(((t + 1) * r) // s - (t * r) // s for t in range(s))


# ---------------------------------------------------------------- A: 3x+q
def cycles_3xq(q, xmax, steps=3000):
    out = []
    for x0 in range(1, xmax, 2):
        if gcd(x0, q) != 1:
            continue
        x, w = x0, []
        for _ in range(steps):
            b = x & 1
            w.append(b)
            x = (3 * x + q) // 2 if b else x // 2
            if x == x0:
                out.append((x0, tuple(w)))
                break
            if x < x0:
                break
    return out


def experiment_A(qmax=2000, xmax=20000):
    rows = []
    for q in range(5, qmax, 2):
        if q % 3 == 0:
            continue
        for x0, w in cycles_3xq(q, xmax):
            s, r = len(w), sum(w)
            if r < 2:
                continue
            lt = tau(w)
            rows.append((q, x0, s, r, lt))
    ok = [x for x in rows if x[4] <= log(1 / 256)]
    zero = [x for x in rows if x[4] == -math.inf]
    print(f"A. 3x+q cycles, 5<=q<{qmax}, min<{xmax}, R>=2: {len(rows)} cycles")
    print(f"   tau=0 (Christoffel rotation): {len(zero)},  tau<=1/256: {len(ok)}")
    big = sorted(rows, key=lambda x: -x[2])[:12]
    print("   longest cycles (q, min, S, R, log10 tau):")
    for q, x0, s, r, lt in big:
        print(f"     q={q:5d} min={x0:6d} S={s:4d} R={r:4d} log10tau={lt/log(10):9.2f}")
    for lo, hi in ((2, 20), (20, 60), (60, 200), (200, 10**9)):
        part = [x for x in rows if lo <= x[2] < hi]
        if part:
            frac = sum(x[4] <= log(1/256) for x in part) / len(part)
            print(f"   S in [{lo},{hi}): {len(part):5d} cycles, share with tau<=1/256: {frac:.3f}")
    return rows


# ---------------------------------------------------------------- B
def rational_cycle(w):
    s, r = len(w), sum(w)
    D = 2**s - 3**r
    x = [Q(affine(w)[1], D)]
    for b in w[:-1]:
        x.append((3**b * x[-1] + b) / 2)
    return x


def phi_factory(lam, scale, H):
    def phi(a):
        b = 2 * a + 1
        lo = (lam * scale / b) ** 2 if b < lam * scale else 0.0
        hi = (b / H) ** 2 if b > H else 0.0
        return max(lo, hi)
    return phi


def dual_bound(rows, lam, delta, scale, H):
    """min over gamma of gamma*Delta + sum_i max_a (phi(a) - gamma ln f(a))."""
    phi = phi_factory(lam, scale, H)
    lines = []
    for key, ts, A, B in rows:
        for a, b in zip(A, B):
            pts = {a, b}
            c = allowed(key, max(a, int((H - 1) // 2) + 1))
            if c <= b:
                pts.add(c)
            d = allowed(key, min(b, math.ceil((lam * scale - 1) / 2) - 1), -1)
            if a <= d:
                pts.add(d)
            lines.append([(phi(p), math.log1p(1 / (4 * p + 1))) for p in pts])
    cand = {0.0}
    for row in lines:
        for (c1, p1) in row:
            for (c2, p2) in row:
                if p1 != p2:
                    cand.add((c1 - c2) / (p1 - p2))

    def val(g):
        return g * delta + sum(max(c - g * p for c, p in row) for row in lines)
    return min((val(g), g) for g in cand)


def experiment_B(words, label):
    print(f"B. {label}")
    for name, w in words:
        s, r = len(w), sum(w)
        lt = tau(w)
        x = rational_cycle(w)
        env = envelope(w, 1, 3, 2, 2)
        h, m = heights(w)
        n = 2 if m >= 450 else 0
        print(f"   {name}: S={s} R={r} log10(tau)={lt/log(10):.2f} "
              f"(1/256 -> {log(1/256)/log(10):.2f}); min c/D={float(min(x)):.4g}")
        if env is None:
            print("      relaxation (4) empty: word excluded")
            continue
        lam, slack, upper, rows = env
        delta = s * log(2) - r * LN3
        # Round the rational cycle into the q=1 classes and test (4)-membership.
        keys = {t: k for k, ts, _, _ in rows for t in ts}
        X = [allowed(keys[t], math.floor(x[t]), -1) for t in range(s)]
        inside = True
        for k, ts, A, B in rows:
            vals = sorted(X[t] for t in ts)
            for i in range(1, len(vals)):
                if vals[i] <= vals[i - 1]:
                    vals[i - 1] = allowed(k, vals[i] - 1, -1)  # crude fix
            if len(set(vals)) < len(vals) or any(not a <= v <= b for a, v, b in zip(A, vals, B)):
                inside = False
        prodX = sum(math.log1p(1 / (4 * v + 1)) for v in X)
        print(f"      rounded c/D inside [A_i,B_i]: {inside}; sum ln f(X)/Delta = {prodX/delta:.6f}")
        ys = sorted(2 * v + 1 for k, ts, A, B in rows for v in B)
        best = None
        for j in range(0, len(ys), max(1, len(ys) // 40)):
            scale = ys[j]
            H = scale * 3 ** ((m + n - 2) / m)
            val, g = dual_bound(rows, float(lam), delta, scale, H)
            phi = phi_factory(float(lam), scale, H)
            sB = sum(phi(v) for k, ts, A, B in rows for v in B)
            if best is None or val < best[0]:
                best = (val, g, scale, sB)
        val, g, scale, sB = best
        print(f"      best dual (6): {val:.4g} = {val/s:.4g}*S at gamma={g:.3g}; "
              f"sum phi(B_i) there = {sB:.4g}; S/256 = {s/256:.4g}")


def perturbed(w, k, seed=1):
    w = list(w)
    rnd = random.Random(seed)
    done = 0
    while done < k:
        i = rnd.randrange(len(w) - 1)
        if w[i] != w[i + 1]:
            w[i], w[i + 1] = w[i + 1], w[i]
            done += 1
    return tuple(w)


def primitive(w):
    return all(w != w[j:] + w[:j] for j in range(1, len(w)))


# ---------------------------------------------------------------- C
def experiment_C(w):
    """Iterate the neighbour sweep (exact, unrounded) to its fixed point."""
    s = len(w)
    x = rational_cycle(w)
    env = envelope(w, 1, 3, 2, 2)
    lam, slack, upper, rows = env
    b = [Q(u) for u in upper]
    for it in range(1, 2001):
        nb = []
        for j in range(s):
            after = (2 * b[(j + 1) % s] - w[j]) / 3 ** w[j]
            before = (3 ** w[j - 1] * b[j - 1] + w[j - 1]) / 2
            nb.append(min(b[j], after, before))
        if nb == b:
            break
        b = nb
    gap = max(float(bj - xj) for bj, xj in zip(b, x))
    low = min(float(bj - xj) for bj, xj in zip(b, x))
    print(f"C. neighbour sweep without rounding, S={s}: {it} rounds; "
          f"b_t - c/D in [{low:.3g}, {gap:.3g}], min c/D = {float(min(x)):.4g}")


if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C"]
    if "A" in which:
        experiment_A()
    if "B" in which:
        c65 = christoffel(65, 41)
        ws = [("Christoffel", c65), ("1 swap", perturbed(c65, 1)),
              ("3 swaps", perturbed(c65, 3)), ("random", tuple(random.Random(7).sample(c65, 65)))]
        experiment_B([(n, w) for n, w in ws if primitive(w)], "S=65, R=41 (Delta=0.0115)")
        if "big" in which:
            c485 = christoffel(485, 306)
            ws = [("Christoffel", c485), ("1 swap", perturbed(c485, 1)),
                  ("4 swaps", perturbed(c485, 4))]
            experiment_B(ws, "S=485, R=306 (Delta=0.00102)")
    if "C" in which:
        experiment_C(perturbed(christoffel(65, 41), 3))
