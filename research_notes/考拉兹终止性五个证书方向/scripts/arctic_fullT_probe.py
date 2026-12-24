"""For each YAH arctic round of the T-0x / T-11 subsystems: which rules of the FULL T
(and of T') does the interpretation fail to weakly orient?  Also test the closed form of
the T-08 round-1 value on canonical binary strings."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arctic_replay import parse_log, compose, ge, gg, top_value, bin_word
T = [('ad','d'),('bd','gd'),('ae','ea'),('af','eb'),('ag','fa'),('be','fb'),('bf','ga'),('bg','gb'),('ce','cb'),('cf','caa'),('cg','cab')]
Tp = [(l, 'fd' if l == 'bd' else r) for l, r in T]
def weak(interp, l, r):
    Ml, vl = compose(interp, l); Mr, vr = compose(interp, r); d = len(Ml)
    return all(ge(Ml[i][j], Mr[i][j]) for i in range(d) for j in range(d)) and all(ge(a, b) for a, b in zip(vl, vr))
pdir = sys.argv[1]
for nm in ['collatz-T-06','collatz-T-07','collatz-T-08','collatz-T-11']:
    for k, rd in enumerate(parse_log(os.path.join(pdir, nm + '.log'))):
        I = rd['interp']
        print(nm, 'round', k+1, 'removes', rd['removed'],
              '| T fails:', [l+'->'+r for l, r in T if not weak(I, l, r)],
              '| T\' fails:', [l+'->'+r for l, r in Tp if not weak(I, l, r)])
I = parse_log(os.path.join(pdir, 'collatz-T-08.log'))[0]['interp']
bad = 0
for x in range(1, 2**14):
    s = format(x, 'b')[1:]
    pred = max(0, len(s.rstrip('0')) - 2) if '1' in s else 0
    if top_value(I, bin_word(x)) != pred: bad += 1
print('T-08 r1 closed form max(0, idx(last 1-bit)-2) mismatches:', bad)
# ternary weight probe: c e^k d, c g^k d, c f^k d
for w in ['e', 'f', 'g']:
    print('T-08 r1', w, [top_value(I, 'c' + w*k + 'd') for k in range(1, 8)],
          'with trailing b:', [top_value(I, 'c' + w*k + 'bd') for k in range(1, 8)])
