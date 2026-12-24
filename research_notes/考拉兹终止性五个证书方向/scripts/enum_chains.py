"""Enumerate *complete* multi-round YAH proofs (chains of round certificates)
for small problems, and classify each chain by whether it is also a proof of
the 3x-1 analogue P'.  A chain transfers iff every round's interpretation
weakly orients all remaining rules of P' and strictly orients the same removed
rules.  Also reports whether P' itself is provable / has a loop.

Usage: python enum_chains.py <yah-repo> problem:kind:d:rw [...]
"""
import sys
import os
import json
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '考拉兹终止性构造证书', 'scripts')))
import yah_compare as yc  # noqa: E402
from pysat.solvers import Cadical153  # noqa: E402
from enum_certs import coeff_vars  # noqa: E402

CAP_PER_ROUND = 3000
CAP_CHAINS = 200000


def certs(system, args):
    """All round certificates (projected on symbol coefficients) that remove >=1 rule."""
    E = yc.yahmain.encode(system, args)
    nv0 = len(E.variables)
    proj = []
    syms = sorted(system.symbols)
    for s in syms:
        proj += coeff_vars(E, s, args.dimension, E.width)
    S = Cadical153(bootstrap_with=E.clauses)
    D = yc.decoder(system, E, args)
    out = []
    while len(out) < CAP_PER_ROUND and S.solve():
        model = S.get_model()
        m = [None] + [False] * nv0
        for lit in model:
            if abs(lit) <= nv0:
                m[abs(lit)] = lit > 0
        interp = D.parseinterp(m)
        removed = []
        for r in system.rules:
            w, s = yc.relate(D, r, interp, args.interpretation)
            if s and (system.full or r.top):
                removed.append(r.idx)
        out.append((interp, tuple(removed)))
        S.add_clause([-v if m[v] else v for v in proj])
    S.delete()
    return out, len(out) >= CAP_PER_ROUND


def transfers(sysP, rules_idx, interp, removed, args):
    sysP.rules = [r for r in sysP.all if r.idx in rules_idx]
    D = yc.decoder(sysP, None, args)
    for r in sysP.rules:
        w, s = yc.relate(D, r, interp, args.interpretation)
        if not w:
            return False
        if r.idx in removed and not s:
            return False
    return True


def run(name, kind, d, rw):
    src = os.path.join(yc.YAH, 'relative', name + '.srs')
    dst = os.path.join(HERE, 'out', name + '-prime.srs')
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    notes = yc.transform_file(src, dst)
    args = yc.mkargs(kind, d, rw, True)
    sysP = yc.load(dst)
    sysP.all = list(sysP.rules)
    stats = Counter()
    capped = [False]
    nchains = [0]
    memo = {}

    def rec(idxs, ok_so_far, depth):
        # idxs: frozenset of remaining rule indices
        if nchains[0] >= CAP_CHAINS:
            capped[0] = True
            return
        system = yc.load(src)
        system.rules = [r for r in system.rules if r.idx in idxs]
        system.symbols = set((x,) for xs in ((r.left + r.right) for r in system.rules) for x in xs)
        if not any(r.strict for r in system.rules):
            nchains[0] += 1
            stats[('transfers' if ok_so_far else 'fails_on_Pprime', depth)] += 1
            return
        if idxs not in memo:
            memo[idxs] = certs(system, args)
        cs, cap = memo[idxs]
        capped[0] |= cap
        if not cs:
            stats[('dead_end', depth)] += 1
            return
        for interp, removed in cs:
            if not removed:
                continue
            ok = ok_so_far and transfers(sysP, idxs, interp, removed, args)
            rec(frozenset(i for i in idxs if i not in removed), ok, depth + 1)

    t0 = time.time()
    rec(frozenset(r.idx for r in yc.load(src).rules), True, 0)
    res = {'problem': name, 'params': f'{kind} d={d} rw={rw}', 'changed': notes,
           'chains': nchains[0], 'capped': capped[0], 'time': round(time.time() - t0, 2),
           'stats': {f'{k[0]}@{k[1]}rounds': v for k, v in sorted(stats.items())}}
    starts = [yc.num_to_string(n) for n in yc.CYCLES_3XM1] + ['cd', 'cbd', 'cad']
    loop = yc.find_loop(dst, starts, maxnodes=50000)
    res['Pprime_loop'] = loop
    if not loop:
        st, rounds = yc.prove(dst, args)
        res['Pprime_same_params'] = st
    return res


if __name__ == '__main__':
    out = []
    for spec in sys.argv[2:]:
        nm, kind, d, rw = spec.split(':')
        r = run(nm, kind, int(d), int(rw))
        out.append(r)
        print(json.dumps(r, ensure_ascii=False), flush=True)
    with open(os.path.join(HERE, 'out', 'enum_chains.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
