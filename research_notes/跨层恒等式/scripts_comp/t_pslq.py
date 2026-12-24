"""Per-word PSLQ (mpmath, 40 digits): is the real-scale rounding residual sum Psi = sum psi(theta_t)
(or P = sum p_t) an integer combination of {sum((x_t)), s(rho_0,D), orbit O, sum kappa, Lambda, log2, log3, 1}?
Random sample of 300 words S in [8,18]; max coefficient 10^4.  python -I -B t_pslq.py"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from cl_core import data, all_words, saw, dedekind
from phase_core import phase
random.seed(3); mp.mp.dps = 40
words = [w for w in all_words(18, Smin=8)]
samp = random.sample(words, 300)
found = {'Psi': 0, 'P': 0}; ex = []
for w in samp:
    o = data(w, rounding=False)
    if o['Q'] == 1: continue
    ph = phase(w, 3, 1, backend='mp', dps=40, profile=False)
    S = o['S']; aD = o['D']
    Psi = sum((ph['n'][t] - ph['L'][t]) for t in range(S))/6
    P = sum(ph['p'])
    sw = [saw(f) for f in o['fr']]
    base = [mp.mpf(sum(sw).numerator)/sum(sw).denominator,
            mp.mpf(dedekind(o['rho'][0], aD).numerator)/dedekind(o['rho'][0], aD).denominator,
            mp.mpf(sum(sw[t]*sw[(t+1) % S] for t in range(S)).numerator)/sum(sw[t]*sw[(t+1) % S] for t in range(S)).denominator,
            mp.mpf(sum(o['kap'])), ph['Lam'], mp.log(2), mp.log(3), mp.mpf(1)]
    for nm, v in (('Psi', Psi), ('P', P)):
        bb = [x for x in base if x != 0]
        rel = mp.pslq([v] + bb, maxcoeff=10**4, maxsteps=10**5)
        if rel is not None and rel[0] != 0:
            found[nm] += 1
            if len(ex) < 5: ex.append((o['w'], nm, rel))
print('words tested:', len(samp), ' relations with nonzero coefficient on target:', found)
for e in ex: print('  ', e)
