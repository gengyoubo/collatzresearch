"""Multi-scale sign fields on rational/integer cycles.
For every word and every scale p=1..S-1 (main q'=round(pR/S)) compute exact sign I^{(p)}_t, exact sign D2_pU(t),
g, masses, zeros, capture, and the (p -> 2p, q''=2q') sign-pattern transfer table, plus (p,q,p+q) negative-set
correlations.  Output: per-word feature rows (pickle) + group summaries.
usage: python -I signfield.py Smax out.pkl [extra]   (extra=1 adds -1,-5,-17, 3x+5, sine words)"""
import sys, os, math, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from multiprocessing import Pool
from ms_core import Cyc, necklaces, free6, runs_cyclic, sine_word, word_of_orbit

def analyse(w, pset=None, pairs=True):
    cy = Cyc(w); S, R, D = cy.S, cy.R, cy.D
    if pset is None: pset = list(range(1, S)) if S > 3 else list(range(1, 3*S))
    T = sum(abs(D)/abs(c) for c in cy.C)           # sum 1/|x_t|
    rows = []
    sI = {}; sU = {}
    pat = np.zeros((27, 3), np.int64)               # (sign_p(t),sign_p(t+p),sign_p(t+2p)) -> sign_{2p}(t)
    for p in pset:
        q = round(p*R/S)
        vals = []; Ivals = []
        neg = 0; zer = 0; Nm = 0.0; Zm = 0.0; sg = 0.0; capt = False; two = True
        sIp = np.zeros(S, np.int8); sUp = np.zeros(S, np.int8)
        for t in range(S):
            v, A, H = cy.DI(t, p, q)
            if max(H)-min(H) > 1: two = False
            s = cy.sgn*v; si = (s > 0)-(s < 0); sIp[t] = si
            sUp[t] = cy.sign_d2U(t, p)
            g = cy.sgn*v/(A[0]*cy.C[t])   # = I_t*|y_t| : sign follows I (for D<0 this is -z/x)
            y = abs(D)/(A[0]*abs(cy.C[t]))
            sg += g
            if si < 0: neg += 1; Nm += -g
            elif si == 0:
                zer += 1; K = 1 + (cy.w[t] == cy.w[(t+2*p) % S]); Zm += K*y
            if v != 0 and free6(v) < abs(D): capt = True
        # 2p transfer with q''=2q
        s2 = np.zeros(S, np.int8)
        for t in range(S):
            v, _, _ = cy.DI(t, 2*p, 2*q); s = cy.sgn*v; s2[t] = (s > 0)-(s < 0)
        idx = (sIp+1)*9 + (np.roll(sIp, -p)+1)*3 + (np.roll(sIp, -2*p)+1)
        np.add.at(pat, (idx, s2+1), 1)
        nz = (sIp != 0) & (sUp != 0)
        rl = runs_cyclic(list(sIp < 0))
        rows.append((p, q, neg, zer, max(rl) if rl else 0, int((sUp < 0).sum()), int((sUp == 0).sum()),
                     int((sIp[nz] == sUp[nz]).sum()), int(nz.sum()), Nm/T, Zm/T, sg/T, capt, two))
        sI[p] = sIp; sU[p] = sUp
    # pair correlations (p,q,p+q) for p<=q, p+q<S
    jac = []; cond = []
    if pairs:
        for p in pset:
            for q in pset:
                if q < p or p+q not in sI: continue
                a = sI[p] < 0; b = sI[q] < 0; c = sI[p+q] < 0
                u = (a | b).sum()
                if u: jac.append((a & b).sum()/u)
                ab = a & b
                if ab.sum(): cond.append((c & ab).sum()/ab.sum())
    return dict(w=''.join(map(str, w)), S=S, R=R, D=D, Q=cy.Q, rows=rows, pat=pat,
                jac=float(np.mean(jac)) if jac else float('nan'), cond=float(np.mean(cond)) if cond else float('nan'))

def group(r):
    if r['D'] < 0: return 'D<0'
    Q = r['Q']
    if Q == 1: return 'D>0,Q=1'
    if Q <= 25: return 'D>0,Q<=25'
    if Q <= 1000: return 'D>0,25<Q<=1000'
    return 'D>0,Q>1000'

def summarise(res, title):
    from collections import defaultdict
    G = defaultdict(list)
    for r in res: G[group(r)].append(r)
    print(f'== {title}')
    print('group | words | (word,p) cells | negI frac | zeroI frac | maxrun/S (max) | negU frac | sign(I)=sign(D2U) | N/T mean | Z/T mean | sum g/T mean | sum g<0 cells | captured cells | uncaptured&has neg | jaccard | P(neg p+q|neg p,q)')
    for k in sorted(G):
        rs = G[k]; cells = [row for r in rs for row in r['rows']]
        S_of = [r['S'] for r in rs for _ in r['rows']]
        n = max(1, sum(r['S'] for r in rs for _ in r['rows']))
        if not cells: print(f'{k} | {len(rs)} | 0 cells'); continue
        negI = sum(c[2] for c in cells)/n; zer = sum(c[3] for c in cells)/n
        mr = max(c[4]/s for c, s in zip(cells, S_of))
        negU = sum(c[5] for c in cells)/n
        agr = sum(c[7] for c in cells)/max(1, sum(c[8] for c in cells))
        Nm = np.mean([c[9] for c in cells]); Zm = np.mean([c[10] for c in cells]); sg = np.mean([c[11] for c in cells])
        sgneg = sum(c[11] < 0 for c in cells); cap = sum(c[12] for c in cells)
        unc_neg = sum((not c[12]) and c[2] > 0 for c in cells)
        jac = np.nanmean([r['jac'] for r in rs]); cond = np.nanmean([r['cond'] for r in rs])
        print(f'{k} | {len(rs)} | {len(cells)} | {negI:.4f} | {zer:.4f} | {mr:.3f} | {negU:.4f} | {agr:.4f} | {Nm:.4f} | {Zm:.4f} | {sg:.4f} | {sgneg} | {cap} | {unc_neg} | {jac:.3f} | {cond:.3f}')
    # pattern table
    pat = sum(r['pat'] for r in res)
    names = '-0+'
    forced_bad = 0; mixed = np.zeros(3, np.int64); tot = pat.sum()
    for i in range(27):
        a, b, c = i//9-1, (i//3) % 3-1, i % 3-1
        trip = (a, b, c)
        if all(s <= 0 for s in trip) and any(s < 0 for s in trip): forced_bad += pat[i, 1]+pat[i, 2]
        elif all(s >= 0 for s in trip) and any(s > 0 for s in trip): forced_bad += pat[i, 0]+pat[i, 1]
        elif trip == (0, 0, 0): forced_bad += pat[i, 0]+pat[i, 2]
        else: mixed += pat[i]
    print(f'  p->2p transfer: cells={tot}, violations of exact sign implication={forced_bad}, mixed-sign triples={mixed.sum()} '
          f'-> outcome (-,0,+) = {tuple(int(x) for x in mixed)}')

def work(w): return analyse(w)

if __name__ == '__main__':
    Smax = int(sys.argv[1]); out = sys.argv[2]; extra = len(sys.argv) > 3 and sys.argv[3] == '1'
    t0 = time.time()
    words = [w for S in range(2, Smax+1) for w in necklaces(S) if 2**S != 3**sum(w)]
    with Pool(15) as pool:
        res = pool.map(work, words, chunksize=64)
    print(f'{len(res)} words, {time.time()-t0:.1f}s')
    summarise([r for r in res], f'all primitive necklaces 2<=S<={Smax}')
    for S0 in sorted({r['S'] for r in res})[-3:]:
        summarise([r for r in res if r['S'] == S0], f'S={S0} only')
    if extra:
        ex = {'-1': [1], '-5': [0, 1, 1], '-17': [0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1]}
        for x0 in (1, 19, 23, 187, 347): ex[f'3x+5:{x0}'] = word_of_orbit(x0, 5)[0]
        for x0 in (1,):
            ex['3x+1:1'] = [1, 0]
        resx = {k: analyse(w) for k, w in ex.items()}
        for k, r in resx.items():
            summarise([r], f'{k} (S={r["S"]}, D={r["D"]}, Q={r["Q"]})')
        res += list(resx.values())
    pickle.dump(res, open(out, 'wb'))
