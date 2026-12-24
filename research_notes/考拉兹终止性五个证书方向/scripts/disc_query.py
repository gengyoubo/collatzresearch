"""Discriminating query only: YAH constraints for round 1 of P plus
'[bd] >= [fd] fails'.  Also loop search / provability of P'.
Usage: python disc_query.py <yah-repo> problem:kind:d:rw [...]"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '考拉兹终止性构造证书', 'scripts')))
import yah_compare as yc  # noqa
from enum_certs import unary_gt_clauses  # noqa
for spec in sys.argv[2:]:
    nm, kind, d, rw = spec.split(':'); d, rw = int(d), int(rw)
    src = os.path.join(yc.YAH, 'relative', nm + '.srs')
    dst = os.path.join(HERE, 'out', nm + '-prime.srs')
    yc.transform_file(src, dst)
    system = yc.load(src)
    args = yc.mkargs(kind, d, rw, True)
    E = yc.yahmain.encode(system, args)
    E.concatenate(('f',), ('d',))  # creates [fd]; ('b','d') exists from rule bd->gd
    E.add(unary_gt_clauses(E, ('f', 'd'), ('b', 'd'), d))
    t = time.time()
    st, m = yc.solve(E.clauses, len(E.variables), 10**6)
    rec = {'problem': nm, 'params': spec, 'disc': st, 't': round(time.time() - t, 2),
           'cnf': [len(E.variables), len(E.clauses)]}
    if st == 'SAT':
        D = yc.decoder(system, E, args); I = D.parseinterp(m)
        rec['example'] = {s[0]: (I[s][0].tolist(), I[s][1].tolist()) for s in sorted(system.symbols)}
    if '--p' in os.environ.get('OPTS', ''):
        starts = [yc.num_to_string(n) for n in yc.CYCLES_3XM1] + ['cd', 'cbd', 'cad']
        rec['Pprime_loop'] = yc.find_loop(dst, starts, maxnodes=50000)
    print(json.dumps(rec), flush=True)
