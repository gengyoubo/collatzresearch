"""Enumerate YAH round-1 certificates for small single-rule-deletion problems
and test whether each one also orients the 3x-1 analogue (bd->gd => bd->fd).

Also runs a *discriminating* SAT query: YAH's constraints for P, plus
"[bd] >= [fd] fails" (the 3x-1 rule is NOT weakly decreasing).

Usage: python enum_certs.py <yah-repo> [problem ...]
Relies on yah_compare.py (imported; it reads sys.argv[1] as the repo path).
"""
import sys
import os
import json
import time
from collections import Counter
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
YC = os.path.join(HERE, '..', '..', '考拉兹终止性构造证书', 'scripts')
sys.path.insert(0, os.path.abspath(YC))
import yah_compare as yc  # noqa: E402  (uses sys.argv[1])
from pysat.solvers import Cadical153  # noqa: E402

CAP = 50000


def coeff_vars(E, sym, d, width):
    vs = []
    for i, j in product(range(d), range(d)):
        vs += [E.index(('M', sym, i, j, b)) for b in range(width)]
    for i in range(d):
        vs += [E.index(('v', sym, i, b)) for b in range(width)]
    return vs


def unary_gt_clauses(E, x, y, d):
    """Return aux literal z with z -> (x > y componentwise somewhere) on string
    parts x, y (matrix entries or vector entries)."""
    zs = []
    W = E.width
    comps = [('M', i, j) for i in range(d) for j in range(d)] + [('v', i) for i in range(d)]
    for c in comps:
        for b in range(W):
            if c[0] == 'M':
                xb = E.index(('M', x, c[1], c[2], b))
                yb = E.index(('M', y, c[1], c[2], b))
            else:
                xb = E.index(('v', x, c[1], b))
                yb = E.index(('v', y, c[1], b))
            z = E.index(('gt', x, y, c, b))
            E.add((-z, xb))
            E.add((-z, -yb))
            zs.append(z)
    return zs


def run(name, kind, d, rw, any_):
    src = os.path.join(yc.YAH, 'relative', name + '.srs')
    dst = os.path.join(HERE, 'out', name + '-prime.srs')
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    notes = yc.transform_file(src, dst)
    args = yc.mkargs(kind, d, rw, any_)
    system = yc.load(src)
    sysP = yc.load(dst)
    E = yc.yahmain.encode(system, args)
    nv0 = len(E.variables)
    syms = sorted(system.symbols)
    proj = []
    for s in syms:
        proj += coeff_vars(E, s, d, E.width)
    assert len(E.variables) == nv0, 'projection created new vars'
    S = Cadical153(bootstrap_with=E.clauses)
    D = yc.decoder(system, E, args)
    Dp = yc.decoder(sysP, None, args)
    stats = Counter()
    examples = {}
    t0 = time.time()
    n = 0
    while n < CAP and S.solve():
        model = S.get_model()
        m = [None] + [False] * nv0
        for lit in model:
            if abs(lit) <= nv0:
                m[abs(lit)] = lit > 0
        interp = D.parseinterp(m)
        removed = []
        for r in system.rules:
            w, s = yc.relate(D, r, interp, kind)
            assert w
            if s and (system.full or r.top):
                removed.append(str(r))
        # same interpretation on P'
        weak_all, removedP = True, []
        bad = []
        for r in sysP.rules:
            w, s = yc.relate(Dp, r, interp, kind)
            if not w:
                weak_all = False
                bad.append(str(r))
            elif s and (sysP.full or r.top):
                removedP.append(str(r))
        key = ('removes=' + '|'.join(removed),
               'P\'weak=' + str(weak_all),
               'P\'removes_same=' + str(weak_all and len(removedP) == len(removed)))
        stats[key] += 1
        if key not in examples:
            examples[key] = {str(s[0]): (interp[s][0].tolist(), interp[s][1].tolist()) for s in syms}
        S.add_clause([-v if m[v] else v for v in proj])
        n += 1
    S.delete()
    rec = {'problem': name, 'params': f'{kind} d={d} rw={rw}', 'changed': notes,
           'n_round1_certs': n, 'capped': n >= CAP, 'enum_time': round(time.time() - t0, 2),
           'classes': [{'class': list(k), 'count': c, 'example': examples[k]} for k, c in stats.most_common()]}

    # discriminating query: P's constraints + [bd] >= [fd] fails
    if notes:
        E2 = yc.yahmain.encode(system, args)
        parts = set()
        p = (('b',), ('d',))
        for st in (('f', 'd'), ('b', 'd')):
            if (st[0],) not in system.symbols:
                for i in range(d):
                    for j in range(d):
                        E2.order(('M', (st[0],), i, j))
                    E2.order(('v', (st[0],), i))
            if (st[0], st[1]) not in parts:
                E2.concatenate((st[0],), (st[1],))
                parts.add((st[0], st[1]))
        zs = unary_gt_clauses(E2, ('f', 'd'), ('b', 'd'), d)
        E2.add(zs)
        t1 = time.time()
        st, mod = yc.solve(E2.clauses, len(E2.variables), 600)
        rec['discriminating_query'] = st
        rec['discriminating_time'] = round(time.time() - t1, 2)
        if st == 'SAT':
            D2 = yc.decoder(system, E2, args)
            interp = D2.parseinterp(mod)
            rec['discriminating_example'] = {str(s[0]): (interp[s][0].tolist(), interp[s][1].tolist()) for s in syms}
    return rec


PARAMS = {p[0]: p[1:] for p in yc.PROBLEMS}

if __name__ == '__main__':
    names = sys.argv[2:] or ['collatz-T-02', 'collatz-T-04', 'collatz-T-05', 'collatz-T-09']
    out = []
    for nm in names:
        rec = run(nm, *PARAMS[nm])
        out.append(rec)
        print(json.dumps(rec, ensure_ascii=False), flush=True)
    with open(os.path.join(HERE, 'out', 'enum_certs.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
