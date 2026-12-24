"""(I1) is lift-independent: replace n_t by n_t + 6*rand for random t, recompute e, E, check
E = (C_0 - D n_0)/6 and gcd(E, D) = G (unless E = 0).  python -I -B t_anylift.py"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cl_core import data, all_words, gcd
random.seed(4)
words = random.sample(list(all_words(18, Smin=6)), 3000)
ok = bad = zero = 0
for w in words:
    o = data(w); S, K, D, G = o['S'], o['K'], o['D'], o['G']
    n = [v + 6*random.randint(-5, 5) for v in o['n']]
    e = [(3**w[t]*n[t] + w[t] - 2*n[(t+1) % S]) for t in range(S)]
    assert all(v % 6 == 0 for v in e); e = [v//6 for v in e]
    E = 0; Nt = 0
    for t in range(S):
        Nt += w[t]; E += e[t]*3**(K - Nt)*2**t
    if 6*E != o['C'][0] - D*n[0]: bad += 1; continue
    if E == 0: zero += 1; continue
    ok += (gcd(E, D) == G); bad += (gcd(E, D) != G)
print('random admissible lifts on 3000 words: identity+gcd ok %d, bad %d, E=0 %d' % (ok, bad, zero))
