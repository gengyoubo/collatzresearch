"""Check |b_t| <= u(K/3+dev)+(2 Lam^2+2u)/3 (u=Lam/S) from carry_energy.md section 2, and the closed form of b_t.
Run: python -I -B bcheck.py"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase_core import phase, lyndon
tot = ok = okform = 0; worst = 0
for S in range(2, 17):
    for w in lyndon(S):
        K = sum(w)
        if K == 0 or 2**S <= 3**K: continue
        o = phase(w, profile=False)
        if o['W'] > 2: continue
        Lam = o['Lam']; u = Lam/S; z = Lam/2
        bound = u*(K/3 + o['dev']) + (2*Lam**2 + 2*u)/3
        tot += 1; ok += (o['maxb'] <= bound); worst = max(worst, o['maxb']/bound)
        # closed form b_t = (r-1) n_t/H_t + gamma A/S + (r/3-gamma) m_t
        r = math.exp(-u); gam = Lam/(6*math.sinh(z))
        A = sum(v/H for v, H in zip(w, o['H']))
        cf = [(r-1)*o['n'][t]/o['H'][t] + gam*A/S + (r/3-gam)*w[t]/o['H'][t] for t in range(S)]
        okform += all(abs(a-b) < 1e-9 for a, b in zip(cf, o['b']))
print('W<=2 words S<=16:', tot, ' |b|<=bound:', ok, ' max ratio maxb/bound %.3f' % worst, ' closed form matches:', okform)
