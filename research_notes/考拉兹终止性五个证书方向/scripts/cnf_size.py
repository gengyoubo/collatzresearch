"""Report CNF size of YAH's order encoding for the full system T (no solving)."""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '考拉兹终止性构造证书', 'scripts')))
import yah_compare as yc  # noqa
path = os.path.join(yc.YAH, 'rules', 'collatz-T.srs')
for kind in ('natural', 'arctic'):
    for d in (1, 2, 3, 4, 5, 6, 7):
        for rw in (2, 4, 8, 12):
            sysT = yc.load(path)
            t = time.time()
            E = yc.yahmain.encode(sysT, yc.mkargs(kind, d, rw, True))
            print(kind, d, rw, len(E.variables), len(E.clauses), round(time.time() - t, 2), flush=True)
