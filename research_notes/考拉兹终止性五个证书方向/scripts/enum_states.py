"""State-based (not chain-based) version of enum_chains.py.

Explores every reachable proof state (set of remaining rules) of a YAH
relative-termination proof, enumerates all round certificates at each state
(projected on symbol coefficients, capped), and checks each one against the
3x-1 analogue P'.  Every complete proof is a path through these states, so
"all (state, certificate) pairs transfer" implies "every proof transfers".

Usage: python enum_states.py <yah-repo> problem:kind:d:rw [...]
"""
import sys
import os
import json
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '考拉兹终止性构造证书', 'scripts')))
import yah_compare as yc  # noqa: E402
import enum_chains as ec  # noqa: E402

ec.CAP_PER_ROUND = int(os.environ.get('CAP', '3000'))


def run(name, kind, d, rw):
    src = os.path.join(yc.YAH, 'relative', name + '.srs')
    dst = os.path.join(HERE, 'out', name + '-prime.srs')
    notes = yc.transform_file(src, dst)
    args = yc.mkargs(kind, d, rw, True)
    sysP = yc.load(dst)
    sysP.all = list(sysP.rules)
    full = frozenset(r.idx for r in yc.load(src).rules)
    todo, seen = [full], {full}
    tot = ok = 0
    capped = False
    per_state = []
    t0 = time.time()
    while todo:
        idxs = todo.pop()
        system = yc.load(src)
        system.rules = [r for r in system.rules if r.idx in idxs]
        system.symbols = set((x,) for xs in ((r.left + r.right) for r in system.rules) for x in xs)
        if not any(r.strict for r in system.rules):
            continue
        cs, cap = ec.certs(system, args)
        capped |= cap
        n_ok = 0
        for interp, removed in cs:
            good = ec.transfers(sysP, idxs, interp, removed, args)
            n_ok += good
            nxt = frozenset(i for i in idxs if i not in removed)
            if removed and nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
        tot += len(cs)
        ok += n_ok
        per_state.append({'remaining_strict': sorted(str(r) for r in system.rules if r.strict),
                          'certs': len(cs), 'transfer': n_ok, 'capped': cap})
    return {'problem': name, 'params': f'{kind} d={d} rw={rw}', 'changed': notes,
            'states': len(per_state), 'certs_total': tot, 'certs_transfer': ok,
            'capped': capped, 'time': round(time.time() - t0, 2), 'per_state': per_state}


if __name__ == '__main__':
    out = []
    for spec in sys.argv[2:]:
        nm, kind, d, rw = spec.split(':')
        r = run(nm, kind, int(d), int(rw))
        out.append(r)
        print(json.dumps(r, ensure_ascii=False), flush=True)
    with open(os.path.join(HERE, 'out', 'enum_states.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
