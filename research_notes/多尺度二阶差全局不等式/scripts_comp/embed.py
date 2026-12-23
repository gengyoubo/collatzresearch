"""Embed real cycles into the joint automata: walk the real orbit, at each t build the track heights G_j and the
functional values I_f from the actual cycle, and check that the automaton step (fun_step) maps state(t) to
state(t+1) and that all layer bounds hold.  usage: python -I embed.py"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from ms_core import Cyc
from joint_auto import MODELS, LAYERS, fun_step

def embed(w, model, p, q, offs_mult):
    """offs_mult: track offsets as multiples of p; heights G_j = N_t(o_j p) - o_j q (q-multiples as in p2p/trip)"""
    cy = Cyc(w); S = cy.S
    nt, funs = MODELS[model]; lay = LAYERS.get(model, (1,)*len(funs))
    def state(t):
        G = tuple(cy.N(t, m*p) - m*q for m in offs_mult)
        Is = []
        for f in funs:
            H = [G[i] for i in f]; mx = max(H); A = [3**(mx-h) for h in H]
            Is.append(sum(l*A[k]*cy.x(t+offs_mult[f[k]]*p) for k, l in enumerate((1, -2, 1))))
        return G, Is
    ok = True; seq = []
    for t in range(S):
        G, Is = state(t); G2, Is2 = state(t+1)
        for f, l in zip(funs, lay):
            if max(G[i] for i in f)-min(G[i] for i in f) > l: ok = False
        b = tuple(cy.w[(t+m*p) % S] for m in offs_mult)
        assert all(G2[j] == G[j]+b[j]-b[0] for j in range(nt))
        for k, f in enumerate(funs):
            d, J, par, _ = fun_step(G, b, f)
            I = Is[k]
            assert I.denominator == 1 and (I.numerator & 1) == par and 2*d*Is2[k] == 3*I+J
        seq.append(tuple(int(i) for i in Is))
    return ok, seq

if __name__ == '__main__':
    m5 = [0, 1, 1]; m17 = [0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1]
    for model, offs in (('p2p', (0, 1, 2, 4)), ('p2pL2', (0, 1, 2, 4)), ('trip', (0, 1, 2, 3, 4))):
        for name, w, wins in (('-5', m5, [(1, 1), (2, 1), (4, 3)]), ('-17', m17, [(5, 3), (6, 4)])):
            for p, q in wins:
                ok, seq = embed(w, model, p, q, offs)
                print(f'{model:6s} {name:4s} window ({p},{q}): layer bounds hold={ok}; I-tuples along the cycle: {seq}')
    for p, q in ((10, 6), (12, 8)):
        ok, seq = embed(m17, 'singleL2', p, q, (0, 1, 2))
        print(f'singleL2 -17 window ({p},{q}): layer bounds hold={ok}; I: {[s[0] for s in seq]}')
