"""Coupled (true) windows on rational 3x+1 cycles: sign runs of I_t = A0* z_t.
Cycle = primitive necklace w (length S, R ones), x_t = c_t/D, D = 2^S-3^R (D>0: positive cycle,
D<0: negative cycle; integer cycles: D|c). Windows 1<=p<S (and p<3S for S<=3), q' in wide family
floor(pR/S)-1..ceil(pR/S)+1.  usage: python -I coupled_cycles.py Smax"""
import sys, json
from collections import defaultdict
def necklaces(n):
    a = [0]*(n+1)
    def gen(i, p):
        if i > n:
            if p == n: yield tuple(a[1:])
            return
        a[i] = a[i-p]; yield from gen(i+1, p)
        if a[i-p] == 0:
            a[i] = 1; yield from gen(i+1, i)
    yield from gen(1, 1)
def cycle_c(w):
    S = len(w); R = sum(w); D = 2**S - 3**R
    c = 0
    for i, b in enumerate(w): c = 3**b*c + (b << i)
    C = []
    for b in w:
        C.append(c); assert (3**b*c + b*D) % 2 == 0; c = (3**b*c + b*D)//2
    assert c == C[0]
    return C, D
def free6(n):
    n = abs(n)
    while n % 2 == 0: n //= 2
    while n % 3 == 0: n //= 3
    return n
def runs(neg):
    """cyclic maximal runs of True; returns list of (start,len); [] if none; [(0,S)] if all"""
    S = len(neg)
    if all(neg): return [(0, S)]
    if not any(neg): return []
    s0 = next(i for i in range(S) if not neg[i])
    out = []; i = 0
    while i < S:
        t = (s0+1+i) % S
        if neg[t]:
            j = 0
            while neg[(t+j) % S]: j += 1
            out.append((t, j)); i += j
        else: i += 1
    return out
def analyse(w):
    C, D = cycle_c(w); S = len(w); R = sum(w); sg = 1 if D > 0 else -1
    pref = [0]
    for b in w*6: pref.append(pref[-1]+b)
    N = lambda t, k: pref[t+k]-pref[t]          # ones in w[t..t+k-1], t<S
    res = []
    pmax = S-1 if S > 3 else 3*S-1
    for p in range(1, pmax+1):
        lo = (p*R)//S - 1; hi = -((-p*R)//S) + 1
        for q in range(max(lo, 0), hi+1):
            st = []
            for t in range(S):
                H = [N(t, i*p) - i*q for i in range(3)]
                m = max(H); A = [3**(m-h) for h in H]
                ID = A[0]*C[t] - 2*A[1]*C[(t+p) % S] + A[2]*C[(t+2*p) % S]   # = D*I_t
                two = max(H)-min(H) <= 1
                st.append((sg*ID, two))
            neg = [s < 0 for s, _ in st]
            unc = all(s == 0 or free6(s) >= abs(D) for s, _ in st)
            rs = runs(neg)
            alltwo = all(two for _, two in st)
            ends = []
            for t0, ln in rs:
                if ln == S: continue
                nxt = st[(t0+ln) % S][0]
                ends.append('zero' if nxt == 0 else 'pos')
            res.append(dict(p=p, q=q, lmax=max([l for _, l in rs], default=0), allneg=all(neg),
                            negfrac=sum(neg)/S, alltwo=alltwo, unc=unc, nruns=len(rs),
                            ends_pos=ends.count('pos'), ends_zero=ends.count('zero')))
    return D, res
if __name__ == '__main__':
    Smax = int(sys.argv[1])
    agg = {}
    examples = defaultdict(list)
    for S in range(1, Smax+1):
        for w in necklaces(S):
            D, res = analyse(w)
            if D == 0: continue
            key = (S, 'D>0' if D > 0 else 'D<0')
            g = agg.setdefault(key, dict(words=0, windows=0, two=0, lmax=0, lmax_two=0, allneg=0, allneg_two=0,
                                         ends_pos=0, ends_zero=0, ends_pos_two=0, ends_zero_two=0))
            g['words'] += 1
            C, _ = cycle_c(w)
            integer = all(c % D == 0 for c in C)
            for r in res:
                g['windows'] += 1; g['lmax'] = max(g['lmax'], r['lmax']); g['allneg'] += r['allneg']
                g['ends_pos'] += r['ends_pos']; g['ends_zero'] += r['ends_zero']
                if r['alltwo']:
                    g['two'] += 1; g['lmax_two'] = max(g['lmax_two'], r['lmax'] if not r['allneg'] else S)
                    g['allneg_two'] += r['allneg']; g['ends_pos_two'] += r['ends_pos']; g['ends_zero_two'] += r['ends_zero']
                if r['unc']:
                    g['unc'] = g.get('unc', 0) + 1
                    L = S if r['allneg'] else r['lmax']
                    if L > g.get('lmax_unc', -1):
                        g['lmax_unc'] = L; g['arg_unc'] = (''.join(map(str, w)), D, r['p'], r['q'], r['alltwo'])
                    if r['alltwo']:
                        g['unc_two'] = g.get('unc_two', 0) + 1
                        g['lmax_unc_two'] = max(g.get('lmax_unc_two', 0), L)
                        g['ends_pos_unc_two'] = g.get('ends_pos_unc_two', 0) + r['ends_pos']
                        g['ends_zero_unc_two'] = g.get('ends_zero_unc_two', 0) + r['ends_zero']
                L2 = S if r['allneg'] else r['lmax']
                if L2 > g.get('lmax_all', -1):
                    g['lmax_all'] = L2; g['arg_all'] = (''.join(map(str, w)), D, r['p'], r['q'], r['alltwo'])
                if r['allneg'] and (integer or len(examples[key]) < 3):
                    examples[key].append((''.join(map(str, w)), D, integer, r['p'], r['q'], r['alltwo']))
    for k in sorted(agg):
        print(k, agg[k])
    print('examples of fully negative windows (word, D, integer cycle?, p, q, two-layer throughout?)')
    for k in sorted(examples):
        print(k, examples[k][:6])
