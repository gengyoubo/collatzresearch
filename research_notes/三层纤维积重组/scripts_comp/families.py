# families.py -- build the obstruction test set and compute layer invariants. usage: python -I families.py out.json
import sys, os, json, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import analyse, lyndon, numerators
from math import gcd
from fractions import Fraction as F

def find_cycles(m, d, LIM, maxS=400, cap=10**18, neg=False):
    """integer cycles of n -> (m n + d)/2 (odd), n/2 (even), identified by min |n| = n0 (odd), gcd(n0,d)=1."""
    out = []
    T = lambda n: (m*n + d)//2 if n & 1 else n//2
    for a0 in range(1, LIM, 2):
        n0 = -a0 if neg else a0
        if gcd(a0, abs(d)) != 1: continue
        n = n0; path = [n0]; ok = False
        for _ in range(20000):
            n = T(n)
            if n == n0: ok = True; break
            if abs(n) < a0 or abs(n) > cap or (n > 0) != (n0 > 0): break
            path.append(n)
        if ok and len(path) <= maxS: out.append(path)
    return out

def rot_word(ns): return [n & 1 for n in ns]

def main(outf):
    t0 = time.time(); objs = []
    def add(fam, label, w, m, d, extra=None):
        r = analyse(w, m, d); r['fam'] = fam; r['label'] = label
        if extra: r.update(extra)
        objs.append(r)
    # (i) trivial
    add('i_trivial', '3x+1 {1,2}', [1, 0], 3, 1)
    # (ii) negative 3x+1
    for n0 in (-1, -5, -17):
        cyc = find_cycles(3, 1, abs(n0)+1, neg=True)
        for path in cyc:
            if path[0] == n0: add('ii_neg3x+1', '3x+1 cycle %d' % n0, rot_word(path), 3, 1)
    # (iii) 3x+q integer primitive cycles, q<=500 coprime to 6, positive; and 3x-q positive (q>1, q<=200)
    for q in range(5, 501, 2):
        if q % 3 == 0: continue
        for path in find_cycles(3, q, 3000 if q > 200 else 20000):
            if any(gcd(n, q) != 1 for n in path): continue
            add('iii_3x+q', '3x+%d min %d' % (q, path[0]), rot_word(path), 3, q, dict(q=q))
    for q in range(5, 201, 2):
        if q % 3 == 0: continue
        for path in find_cycles(3, -q, 5000):
            if any(gcd(n, q) != 1 for n in path): continue
            add('iii_3x-q', '3x-%d min %d' % (q, path[0]), rot_word(path), 3, -q, dict(q=-q))
    print('3x+q done', len(objs), time.time()-t0, flush=True)
    # (iv) rational 3x+1, all Lyndon words S<=16 with K>=1 (excluding trivial 01, and the 4 integral words)
    for S in range(1, 17):
        for w in lyndon(S):
            if sum(w) == 0: continue
            s = ''.join(map(str, w))
            if s in ('01', '1', '011', '00011110111'): continue
            add('iv_rational', 'rat ' + s, w, 3, None)
    print('rational done', len(objs), time.time()-t0, flush=True)
    # (v) other multipliers
    for m, d, LIM in ((5, 1, 20000), (7, 1, 20000), (181, 1, 2000)):
        for path in find_cycles(m, d, LIM, maxS=400, cap=10**30):
            add('v_mx+1', '%dx+1 min %d' % (m, path[0]), rot_word(path), m, 1)
    print('mx+1 done', len(objs), time.time()-t0, flush=True)
    # (vi) Belaga-Mignotte: random primitive words realised in 3x+D (n_t = c_t)
    rnd = random.Random(20261223)
    cnt = 0; seen = set()
    while cnt < 300:
        S = rnd.randint(5, 60)
        K = max(1, min(S-1, int(round(S*0.6309 + rnd.gauss(0, 1.5)))))
        pos = rnd.sample(range(S), K); w = [1 if i in pos else 0 for i in range(S)]
        rots = [w[i:]+w[:i] for i in range(S)]
        if any(r == w and i > 0 for i, r in enumerate(rots)): continue   # not primitive
        key = min(''.join(map(str, r)) for r in rots)
        if key in seen: continue
        seen.add(key)
        c, D, _ = numerators(w)
        if D == 0: continue
        add('vi_BM', 'BM S=%d K=%d' % (S, K), w, 3, D, dict(q=D)); cnt += 1
    print('BM done', len(objs), time.time()-t0, flush=True)
    def enc(o):
        if isinstance(o, F): return str(o)
        raise TypeError(type(o))
    for r in objs:
        if 'n' in r: r['n'] = [str(v) if abs(v) > 2**53 else v for v in r['n']]
        if 'nmin' in r: r['nmin'] = str(r['nmin'])
        r['D'] = str(r['D']); r['c_cmodD'] = str(r['c_cmodD']); r['bw'] = str(r['bw']); r['G'] = str(r['G'])
        if r.get('c_Phi1') is not None: r['c_Phi1'] = str(r['c_Phi1'])
        if 'q' in r: r['q'] = str(r['q'])
        if 'd' in r: r['d'] = str(r['d'])
        r['g_k'] = [str(v) for v in r['g_k']]
        r['g_kap_set'] = [str(v) for v in r['g_kap_set']][:20]
        for W in r['wins']:
            W['Dp'] = str(W['Dp']); W['gcdDDp'] = str(W['gcdDDp'])
    json.dump(objs, open(outf, 'w'), default=enc)
    print('total', len(objs), 'time', time.time()-t0)

if __name__ == '__main__': main(sys.argv[1])
