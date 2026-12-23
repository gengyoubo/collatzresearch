"""Integer-like D>0 cycles (real primitive 3x+q cycles, q<=999, Q=q) versus shape-matched rational controls.
Controls per real word: 3 'local' perturbations (2 random adjacent transpositions 10<->01, same S,R, same macro
shape, Q generic) and 1 random shuffle.  Multi-scale features (all p=1..S-1, q'=round(pR/S)) from signfield.analyse.
Then: paired comparison + LP (hinge) separability with sign-only features vs. features that include zeros.
usage: python -I familyq.py Smin Smax out.pkl"""
import sys, os, json, random, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from multiprocessing import Pool
from signfield import analyse
from ms_core import Cyc

HERE = os.path.dirname(os.path.abspath(__file__))
def regen(q, y0):
    c = [y0]; y = y0
    while True:
        y = (3*y+q)//2 if y & 1 else y//2
        if y == y0: break
        c.append(y)
    return [v & 1 for v in c]
def primitive(w):
    s = ''.join(map(str, w)); return (s+s).find(s, 1) == len(s)
def perturb(w, rng, k=2):
    w = list(w); S = len(w)
    for _ in range(100):
        v = list(w)
        for _ in range(k):
            cand = [i for i in range(S) if v[i] != v[(i+1) % S]]
            i = rng.choice(cand); j = (i+1) % S; v[i], v[j] = v[j], v[i]
        if v != w and primitive(v): return v
    return None
FEATS_SIGN = ['negI', 'negU', 'maxrun', 'N', 'sumg', 'sgneg', 'jac', 'cond', 'agree']
FEATS_INT = ['zero', 'Z', 'unc']
def features(r):
    rows = r['rows']; S = r['S']
    f = {}
    f['negI'] = np.mean([c[2] for c in rows])/S
    f['zero'] = np.mean([c[3] for c in rows])/S
    f['maxrun'] = max(c[4] for c in rows)/S
    f['negU'] = np.mean([c[5] for c in rows])/S
    f['agree'] = sum(c[7] for c in rows)/max(1, sum(c[8] for c in rows))
    f['N'] = np.mean([c[9] for c in rows]); f['Z'] = np.mean([c[10] for c in rows]); f['sumg'] = np.mean([c[11] for c in rows])
    f['sgneg'] = np.mean([c[11] < 0 for c in rows]); f['unc'] = np.mean([not c[12] for c in rows])
    f['jac'] = r['jac'] if r['jac'] == r['jac'] else 0.0; f['cond'] = r['cond'] if r['cond'] == r['cond'] else 0.0
    return f
def work(item):
    tag, q, w = item
    r = analyse(w); r['tag'] = tag; r['qsrc'] = q; r['feat'] = features(r)
    del r['pat']
    return r

def lp_sep(X, y, C_pos=1.0):
    """min sum xi, y_i (w.x_i + b) >= 1 - xi; returns train accuracy, #pos violated, #neg violated"""
    from scipy.optimize import linprog
    n, m = X.shape
    # variables: w (m, free), b (free), xi (n, >=0)
    c = np.concatenate([np.zeros(m+1), np.where(y > 0, C_pos, 1.0)])
    A = np.hstack([-(y[:, None]*X), -y[:, None], -np.eye(n)])
    bnd = [(None, None)]*(m+1) + [(0, None)]*n
    res = linprog(c, A_ub=A, b_ub=-np.ones(n), bounds=bnd, method='highs')
    wv = res.x[:m]; b = res.x[m]; s = X @ wv + b
    return float(((s > 0) == (y > 0)).mean()), int(((s <= 0) & (y > 0)).sum()), int(((s > 0) & (y < 0)).sum()), wv, b

if __name__ == '__main__':
    Smin, Smax, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = random.Random(7); t0 = time.time()
    d = json.load(open(os.path.join(HERE, 'data', 'real_q_999.json')))
    u = sorted(set((r['q'], r['ymin']) for r in d['rows'] if r['src'] == 'real'))
    items = []
    for q, y0 in u:
        w = regen(q, y0)
        if not (Smin <= len(w) <= Smax) or not primitive(w): continue
        assert Cyc(w).Q == q
        items.append(('real', q, w))
        for k in range(3):
            v = perturb(w, rng)
            if v: items.append(('local', q, v))
        v = list(w); rng.shuffle(v)
        if primitive(v): items.append(('shuffle', q, v))
    with Pool(15) as pool:
        res = pool.map(work, items, chunksize=4)
    print(f'{len(res)} words ({sum(r["tag"]=="real" for r in res)} real) in {time.time()-t0:.1f}s')
    pickle.dump(res, open(out, 'wb'))
    keys = FEATS_SIGN + FEATS_INT
    for tag in ('real', 'local', 'shuffle'):
        rs = [r for r in res if r['tag'] == tag]
        Q = np.array([r['Q'] for r in rs])
        print(f'{tag:8s} n={len(rs):5d} median log10 Q={np.median(np.log10(Q.astype(float))):.2f} ' +
              ' '.join(f'{k}={np.mean([r["feat"][k] for r in rs]):.4f}' for k in keys))
    # paired: real vs its local perturbations
    print('paired real - mean(local) (same q, same S): mean diff, frac(real>local), frac(real<local)')
    byq = {}
    for r in res: byq.setdefault((r['qsrc'], r['S'], r['R']), {}).setdefault(r['tag'], []).append(r)
    for k in keys:
        diffs = []
        for g in byq.values():
            if 'real' in g and 'local' in g:
                for rr in g['real']:
                    diffs.append(rr['feat'][k] - np.mean([x['feat'][k] for x in g['local']]))
        diffs = np.array(diffs)
        print(f'  {k:7s} n={len(diffs)} mean={diffs.mean():+.4f} >0:{(diffs>1e-12).mean():.3f} <0:{(diffs<-1e-12).mean():.3f}')
    # LP separability
    for ctrl in ('local', 'shuffle'):
        rs = [r for r in res if r['tag'] in ('real', ctrl)]
        y = np.array([1.0 if r['tag'] == 'real' else -1.0 for r in rs])
        for name, ks in (('sign-only', FEATS_SIGN), ('sign+S', FEATS_SIGN+['S']), ('with zeros/capture', FEATS_SIGN+FEATS_INT)):
            X = np.array([[r['feat'][k] if k != 'S' else r['S']/100 for k in ks] for r in rs])
            mu = X.mean(0); sd = X.std(0)+1e-12; Xs = (X-mu)/sd
            acc, pv, nv, wv, b = lp_sep(Xs, y)
            acc2, pv2, nv2, _, _ = lp_sep(Xs, y, C_pos=50.0)
            print(f'LP real vs {ctrl:7s} [{name}] n={len(y)} (+{int((y>0).sum())}) acc={acc:.3f} miss_real={pv} miss_ctrl={nv}; '
                  f'real-weighted(50x): miss_real={pv2} ctrl_not_separated={nv2}')
            if name == 'with zeros/capture':
                print('   weights:', {k: round(float(v), 3) for k, v in zip(ks, wv)})
