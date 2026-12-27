"""Counter-test: the real-size layer of VII ([m_circ, ell] for the low point) is d-blind:
every anchored word's rational low point c_min/D lies in it, i.e. every word is a 3x+D cycle that
passes the box. All exclusion power must come from integrality + residues."""
import math, sys
from fractions import Fraction
from sieve_budget import anchored_words, exact_ell
S, R = int(sys.argv[1]), int(sys.argv[2])
D = 2**S - 3**R
lam = S*math.log(2) - R*math.log(3)
m_circ = (1 - (2/3)**R)/(math.exp(lam)-1)
ell = exact_ell(S, R)
lo, hi, n, out = float('inf'), 0.0, 0, 0
for w in anchored_words(S, R):
    g = list(w); n += 1
    best = None
    for s in range(R):
        gg = g[s:]+g[:s]
        G = 0; c = 0
        for k in range(R):
            c += 3**(R-1-k) * 2**G
            G += gg[k]
        x = c / D
        best = x if best is None or x < best else best
    lo = min(lo, best); hi = max(hi, best)
    if not (m_circ - 1e-9 <= best <= ell + 1e-9): out += 1
print(f"(S,R)=({S},{R}) words={n} m_circ={m_circ:.3f} ell={ell:.3f} low point range=[{lo:.3f},{hi:.3f}] outside box: {out}")
