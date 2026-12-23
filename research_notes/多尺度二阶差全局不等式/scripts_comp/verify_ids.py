"""Exact verification of multi-scale identities.
 (U1) D2_{2p}U(t) = D2_pU(t)+2D2_pU(t+p)+D2_pU(t+2p)                     [float residual]
 (U2) D2_{p+q}U(t) = D2_pU(t+2q)+2 Dp Dq U(t+q)+D2_qU(t)                  [float residual]
 (Z1) z^{(2p),2q'}_t = z_t + 2 r_t z_{t+p} + r_t r_{t+p} z_{t+2p}          [exact, Fractions]
 (Z2) z^{(p+q),q'_p+q'_q}_t = 3^{2q'_q-N_t(2q)} z^{(p)}_{t+2q} + 2*3^{q'_q-N_t(q)} M_{t+q} + z^{(q)}_t
 (Z3) z^{(mp), mq'}_t = sum_{j=0}^{2m-2} c_j 3^{jq'-N_t(jp)} z^{(p)}_{t+jp}, c_j=min(j+1,2m-1-j)
      and on a cycle, with mp = kS + r (r>=1):  z^{(mp),mq'} = z^{(r), mq'-kR}            [exact]
 (S1) sign implication from Z1: z_t,z_{t+p},z_{t+2p} all <=0, not all 0  =>  z^{(2p)}_t<0
 (R1) one-step recursion 2 d I_{t+1} = 3 I_t + J_t at every scale (when I defined with A-normalisation)
usage: python -I verify_ids.py"""
import sys, os, random, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from ms_core import Cyc, necklaces, sine_word, word_of_orbit

def zf(cy, t, p, q):
    return cy.x(t) - 2*Fr(3)**(q-cy.N(t, p))*cy.x(t+p) + Fr(3)**(2*q-cy.N(t, 2*p))*cy.x(t+2*p)
def Mf(cy, s, p, qp, q, qq):
    return (cy.x(s) - Fr(3)**(qp-cy.N(s, p))*cy.x(s+p) - Fr(3)**(qq-cy.N(s, q))*cy.x(s+q)
            + Fr(3)**(qp+qq-cy.N(s, p+q))*cy.x(s+p+q))
def dU(cy, t, k):  # U(t+k)-U(t) = log(x_{t+k}/x_t) - N_t(k) log3 + k log2
    return cy.logC[(t+k) % cy.S] - cy.logC[t % cy.S] - cy.N(t, k)*math.log(3) + k*math.log(2)
def d2(cy, t, p): return dU(cy, t+p, p) - dU(cy, t, p)

def check_cycle(cy, rng, ntest=40):
    S, R = cy.S, cy.R
    out = dict(U1=0.0, U2=0.0, Z1=0, Z2=0, Z3=0, Z3wrap=0, S1viol=0, S1cases=0, R1=0, n=0, d2cons=0.0)
    for _ in range(ntest):
        t = rng.randrange(S); p = rng.randrange(1, 2*S+1); q = rng.randrange(1, 2*S+1)
        qp = round(p*R/S) + rng.choice((-1, 0, 0, 1)); qq = round(q*R/S) + rng.choice((-1, 0, 0, 1))
        out['n'] += 1
        # U-level
        out['U1'] = max(out['U1'], abs(d2(cy, t, 2*p) - (d2(cy, t, p)+2*d2(cy, t+p, p)+d2(cy, t+2*p, p))))
        mix = dU(cy, t+q+p, q) - dU(cy, t+q, q)     # Dp Dq U(t+q)
        out['U2'] = max(out['U2'], abs(d2(cy, t, p+q) - (d2(cy, t+2*q, p)+2*mix+d2(cy, t, q))))
        out['d2cons'] = max(out['d2cons'], abs(d2(cy, t, p) - cy.d2U(t, p)))
        # Z1
        z0, z1, z2 = zf(cy, t, p, qp), zf(cy, t+p, p, qp), zf(cy, t+2*p, p, qp)
        r0 = Fr(3)**(qp-cy.N(t, p)); r1 = Fr(3)**(qp-cy.N(t+p, p))
        Z2p = zf(cy, t, 2*p, 2*qp)
        out['Z1'] += Z2p != z0 + 2*r0*z1 + r0*r1*z2
        if max(z0, z1, z2) <= 0 and (z0, z1, z2) != (0, 0, 0):
            out['S1cases'] += 1; out['S1viol'] += not (Z2p < 0)
        # Z2
        lhs = zf(cy, t, p+q, qp+qq)
        rhs = (Fr(3)**(2*qq-cy.N(t, 2*q))*zf(cy, t+2*q, p, qp) + 2*Fr(3)**(qq-cy.N(t, q))*Mf(cy, t+q, p, qp, q, qq)
               + zf(cy, t, q, qq))
        out['Z2'] += lhs != rhs
        # Z3 with m in 2..6, and wrap
        m = rng.randrange(2, 7)
        tri = sum(min(j+1, 2*m-1-j)*Fr(3)**(j*qp-cy.N(t, j*p))*zf(cy, t+j*p, p, qp) for j in range(2*m-1))
        Zm = zf(cy, t, m*p, m*qp)
        out['Z3'] += Zm != tri
        k, r = divmod(m*p, S)
        if r >= 1:
            out['Z3wrap'] += Zm != zf(cy, t, r, m*qp-k*R)
        # R1 at scale p (any layers)
        v0 = cy.DI(t, p, qp); v1 = cy.DI(t+1, p, qp)
        A = v0[1]; bits = [cy.w[(t+i*p) % S] for i in range(3)]
        raw = [A[i]*3**(1-bits[i]) for i in range(3)]; dd = min(raw)
        J = sum(l*A[i]*bits[i] for i, l in enumerate((1, -2, 1)))
        out['R1'] += 2*dd*Fr(v1[0], cy.D) != 3*Fr(v0[0], cy.D) + J
    return out

if __name__ == '__main__':
    rng = random.Random(1); t0 = time.time()
    fams = {}
    fams['necklaces S<=12 (D!=0)'] = [Cyc(w) for S in range(2, 13) for w in necklaces(S) if 2**S != 3**sum(w)]
    fams['neg integer cycles -1,-5,-17'] = [Cyc([1]), Cyc([0, 1, 1]), Cyc([0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1])]
    tx5 = []
    for x0 in (1, 19, 23, 187, 347):
        w, xs = word_of_orbit(x0, 5); tx5.append(Cyc(w))
    fams['3x+5 cycles (1,19,23,187,347)'] = tx5
    fams['sine words (65,41),(485,306) amp .2/.45'] = [Cyc(sine_word(65, 41, .2)), Cyc(sine_word(65, 41, .45)),
                                                     Cyc(sine_word(485, 306, .2))]
    for name, cys in fams.items():
        tot = {}
        for cy in cys:
            o = check_cycle(cy, rng, 40 if cy.S < 100 else 15)
            for k, v in o.items():
                tot[k] = max(tot.get(k, 0), v) if isinstance(v, float) else tot.get(k, 0)+v
        print(f'{name}: words={len(cys)} ' + ' '.join(f'{k}={v:.2e}' if isinstance(v, float) else f'{k}={v}' for k, v in tot.items()))
    # 3x+5 cycles: Q check
    print('3x+5 cycles S,R,D,Q:', [(c.S, c.R, c.D, c.Q) for c in tx5])
    print('neg cycles S,R,D,Q:', [(c.S, c.R, c.D, c.Q) for c in fams['neg integer cycles -1,-5,-17']])
    # Z1 on real trajectory segments (non-cyclic): exact ints
    bad = 0; cases = 0; s1 = 0; s1c = 0
    for n in rng.sample(range(3, 10**6), 300):
        xs = [n]; w = []
        while xs[-1] != 1:
            x = xs[-1]; b = x & 1; w.append(b); xs.append((3*x+1)//2 if b else x//2)
        L = len(xs); pre = [0]
        for b in w: pre.append(pre[-1]+b)
        for _ in range(20):
            p = rng.randrange(1, max(2, L//4)); qp = round(0.63*p) + rng.choice((-1, 0, 1))
            if 4*p >= L: continue
            t = rng.randrange(0, L-4*p)
            Nf = lambda s, k: pre[s+k]-pre[s]
            z = lambda s, pp, qq: Fr(xs[s]) - 2*Fr(3)**(qq-Nf(s, pp))*xs[s+pp] + Fr(3)**(2*qq-Nf(s, 2*pp))*xs[s+2*pp]
            r0 = Fr(3)**(qp-Nf(t, p)); r1 = Fr(3)**(qp-Nf(t+p, p))
            a, b_, c = z(t, p, qp), z(t+p, p, qp), z(t+2*p, p, qp)
            cases += 1; bad += z(t, 2*p, 2*qp) != a + 2*r0*b_ + r0*r1*c
    print(f'trajectories n<=1e6 (300 samples): Z1 cases={cases} mismatches={bad}')
    print(f'time {time.time()-t0:.1f}s')
