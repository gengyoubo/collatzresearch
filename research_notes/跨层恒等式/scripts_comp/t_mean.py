"""Why is mean sum((x_t)) ~ -1/2?  Class means, and per-word decomposition into even/odd-step parts.
python -I -B t_mean.py [SMAX]"""
import sys, os, statistics as st
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cl_core import data, all_words, saw
from fractions import Fraction as F
SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
cls = {}; allv = []
for w in all_words(SMAX, Smin=10):
    o = data(w, rounding=False)
    if o['Q'] == 1: continue
    S, K = o['S'], o['K']; fr = o['fr']
    sw = [float(saw(f)) for f in fr]
    ev = sum(sw[t] for t in range(S) if not w[t]); od = sum(sw[t] for t in range(S) if w[t])
    # after-even-step terms: t such that w_{t-1}=0
    ae = sum(sw[t] for t in range(S) if not w[t-1]); ao = sum(sw[t] for t in range(S) if w[t-1])
    cls.setdefault((S, K), []).append((sum(sw), ev, od, ae, ao, o['kap'].count(-1)))
    allv.append((sum(sw), ev, od, ae, ao))
print('per-word means over all S in [10,%d]: total %.4f | at even t %.4f | at odd t %.4f | after even %.4f | after odd %.4f'
      % (SMAX, *[st.mean([v[i] for v in allv]) for i in range(5)]))
print('class means (S,K,D, n, mean sum saw, mean even-part, mean odd-part, mean after-odd-part):')
for (S, K), v in sorted(cls.items()):
    if len(v) >= 100:
        print('  ', S, K, 2**S - 3**K, len(v), '%.3f %.3f %.3f %.3f' % (st.mean(x[0] for x in v), st.mean(x[1] for x in v), st.mean(x[2] for x in v), st.mean(x[4] for x in v)))
