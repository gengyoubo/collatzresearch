"""Multi-scale version of the finite lemma of signed_lower.md sec.3, by LP.
Single scale (reproduce):  K + (2d/3) V(A') - V(A) >= c * sum_i A_i  over all two-layer->two-layer transitions;
  optimum c = 5/24.
Joint (p,2p) [q''=2q'] and (p,q): state s = track heights; in units of 1/x_t (multiply SL's inequality by A0):
  K_p/A0^p + mu*K_2/A0^2 + (2/3^{b0}) V(s') - V(s) >= c * ( sum A^p_i/A0^p + mu * sum A^2_i/A0^2 ).
Summing over a cycle (as in SL) gives  sum_t (K_p y^p_t + mu K_2 y^2_t) >= 3c(1+mu) T (1-eps),
hence  Z_p+mu Z_2 + 2(N_p + mu N_2) > (3c - 1/2)(1+mu) T  [using sum g < T/2 at both scales].
Separate lemmas give c=5/24 (3c-1/2 = 1/8). Question: does the joint LP give c > 5/24?
usage: python -I lp_lemma.py"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from joint_auto import MODELS, hstates, fun_step

def lp(model, mu, Kmode='K'):
    nt, funs = MODELS[model]
    HS, TR = hstates(nt, funs); idx = {G: i for i, G in enumerate(HS)}; n = len(HS)
    wts = [1.0] + [mu]*(len(funs)-1)
    A_ub = []; b_ub = []
    for G in HS:
        for b, G2 in TR[G]:
            lhs_const = 0.0; rhs = 0.0
            for f, wf in zip(funs, wts):
                d, J, par, A = fun_step(G, b, f)
                K = 1 + (b[f[0]] == b[f[2]])
                lhs_const += wf*K/A[0]
                rhs += wf*sum(A)/A[0]
            # constraint:  lhs_const + (2/3^b0) V(s') - V(s) - c*rhs >= 0
            row = np.zeros(n+1)
            row[idx[G2]] += 2/3**b[0]; row[idx[G]] -= 1; row[n] = -rhs
            A_ub.append(-row); b_ub.append(lhs_const)
    c = np.zeros(n+1); c[n] = -1
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(None, None)]*n+[(None, None)], method='highs')
    return res.x[n], len(A_ub), n, res.x[:n], HS

def lp_single():
    """exactly SL's normalisation: K + (2d/3)V(A') - V(A) >= c sum A"""
    nt, funs = MODELS['single']; HS, TR = hstates(nt, funs)
    def Aof(G):
        H = list(G); m = max(H); return tuple(3**(m-h) for h in H)
    As = sorted({Aof(G) for G in HS}); idx = {a: i for i, a in enumerate(As)}; n = len(As)
    A_ub = []; b_ub = []; seen = set()
    for G in HS:
        for b, G2 in TR[G]:
            d, J, par, A = fun_step(G, b, funs[0]); A2 = Aof(G2)
            key = (A, b, A2)
            if key in seen: continue
            seen.add(key)
            K = 1 + (b[0] == b[2])
            row = np.zeros(n+1); row[idx[A2]] += 2*d/3; row[idx[A]] -= 1; row[n] = -sum(A)
            A_ub.append(-row); b_ub.append(K)
    c = np.zeros(n+1); c[n] = -1
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(None, None)]*(n+1), method='highs')
    return res.x[n], len(A_ub), dict(zip(As, res.x[:n]))

if __name__ == '__main__':
    c, m, V = lp_single()
    print(f'single (SL normalisation): transitions={m}, c*={c:.10f} (5/24={5/24:.10f}); V={ {k: round(v*24, 4) for k, v in V.items()} } (x24)')
    c1, m1, n1, _, _ = lp('single', 0.0)
    print(f'single (1/x normalisation): transitions={m1} states={n1} c*={c1:.10f}')
    for model in ('p2p', 'pq'):
        for mu in (0.0, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 10.0):
            c, m, n, V, HS = lp(model, mu)
            print(f'{model:4s} mu={mu:5.2f}: transitions={m} states={n} c*={c:.10f}  3c-1/2={3*c-0.5:.6f}  '
                  f'(separate-lemma value 5/24 -> 0.125); c/(5/24)={c/(5/24):.6f}')
