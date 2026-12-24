"""P-blindness table: every obstruction-family cycle word evaluated twice, as the family's own map
(d = q, m) and as 3x+1 / 5x+1 with d = 1 on the same word. Reports G, Q, HH, sum saw, s(rho_0,D),
orbit sum O, E = (X_0 - D n_0)/(2m), gcd(E,|D|), and the (2-a)-weighted identity.
Also distribution statistics of sum saw = sum ((x_t)) on all 3x+1 words S<=SMAX.
python -I -B t_families.py [SMAX]"""
import sys, os, time, math, statistics
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cl_core import data, all_words, dedekind, saw, gcd
from fam_list import family_objects
from fractions import Fraction as F

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
t0 = time.time()

def row(w, m, d):
    o = data(w, m, d)
    S = o['S']; aD = abs(o['D']); mm = 2*m
    sw = [saw(f) for f in o['fr']]
    E = F(o['X'][0] - o['D']*o['n'][0], mm)
    assert E.denominator == 1; E = int(E)
    return dict(G=o['G'], Q=o['Q'], HH=o['HH'], saw=sum(sw), sD=dedekind(o['rho'][0], aD),
                O=sum(sw[t]*sw[(t+1) % S] for t in range(S)), E=E, gE=gcd(E, aD), kap=sum(o['kap']),
                psi=sum(o['psi']))

print('family | word | S K D | as own map (d=q): G Q HH sum saw  E gcd(E,D) | same word d=1: G Q HH sum saw  s(rho0,D) O  E gcd(E,D) sum psi')
for nm, m, d, w, mn in family_objects():
    S = len(w); K = sum(w); D = 2**S - m**K
    if abs(D) == 1: continue
    a = row(w, m, d); b = row(w, m, 1)
    print('%s | %s | %d %d %d | %d %d %d %s %d %d | %d %d %d %s %s %s %d %d %.4f' % (
        nm, ''.join(map(str, w)), S, K, D, a['G'], a['Q'], a['HH'], a['saw'], a['E'], a['gE'],
        b['G'], b['Q'], b['HH'], b['saw'], b['sD'], b['O'], b['E'], b['gE'], b['psi']))

# distribution of sum saw on 3x+1 words
vals = []; ex0 = 0; byS = {}
for w in all_words(SMAX):
    o = data(w, rounding=False)
    if o['Q'] == 1: continue
    s = sum(saw(f) for f in o['fr'])
    vals.append((o['S'], float(s), o['G'], o['Q'], o['w']))
    if s == 0: ex0 += 1
    byS.setdefault(o['S'], []).append(float(s))
print('\nsum ((x_t)) over %d words with Q>1: exactly 0 for %d words' % (len(vals), ex0))
for S in sorted(byS):
    v = byS[S]
    if len(v) > 20:
        print('  S=%2d n=%5d mean=%+.4f sd=%.4f sd/sqrt(S)=%.4f min=%+.3f max=%+.3f' % (
            S, len(v), statistics.mean(v), statistics.pstdev(v), statistics.pstdev(v)/math.sqrt(S), min(v), max(v)))
# correlation with log Q and G>1
import statistics as st
xs = [math.log(q) for _, _, _, q, _ in vals]; ys = [abs(s) for _, s, _, _, _ in vals]
mx, my = st.mean(xs), st.mean(ys)
cov = sum((a-mx)*(b-my) for a, b in zip(xs, ys))/len(xs)
print('  Pearson(|sum saw|, log Q) = %.4f' % (cov/(st.pstdev(xs)*st.pstdev(ys))))
g1 = [abs(s) for _, s, g, _, _ in vals if g == 1]; g2 = [abs(s) for _, s, g, _, _ in vals if g > 1]
print('  mean |sum saw|: G=1 %.4f (n=%d), G>1 %.4f (n=%d)' % (st.mean(g1), len(g1), st.mean(g2), len(g2)))
zs = [v for v in vals if v[1] == 0][:8]
print('  examples with sum saw = 0:', [(v[4], v[2], v[3]) for v in zs])
print('time %.1fs' % (time.time() - t0))
