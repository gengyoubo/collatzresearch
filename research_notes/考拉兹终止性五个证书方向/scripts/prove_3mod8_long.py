"""Longer (900 s) attempts on the 3x-1 versions of T-3mod8 and the 3x+1 original, in parallel."""
import sys, os, json, subprocess
sys.argv = [sys.argv[0]] + sys.argv[1:3]
__file__ = os.path.abspath('prove_3xm1.py')
src = open('prove_3xm1.py').read().split('def main')[0]
exec(src)
T8orig = ['ad ->| d', 'aabd ->| ebad', 'babd ->| gaad', 'bbbd ->| gbbd'] + SH
jobs = [("T-3mod8(orig,pysat)", T8orig), ] + [(n, r) for n, r, k, d, rw in PROBS if n in ("T-3mod8'same", "T-3mod8'conj")]
procs = []
for name, rules in jobs:
    path = os.path.join(HERE, 'long_%d.srs' % len(procs))
    open(path, 'w').write('\n'.join(rules) + '\n')
    code = CHILD % (REPO, CMPDIR, 'natural', 3, 11, path)
    procs.append((name, path, subprocess.Popen([PY, '-W', 'ignore', '-c', code], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, cwd=CMPDIR)))
for name, path, p in procs:
    try:
        out, _ = p.communicate(timeout=900)
        lines = [l for l in out.splitlines() if l.startswith('{')]
        r = json.loads(lines[-1]) if lines else {'status': 'ERR'}
    except subprocess.TimeoutExpired:
        p.kill(); r = {'status': 'TIMEOUT>900s'}
    r['problem'] = name; r['params'] = 'natural d=3 rw=11'
    print(json.dumps(r), flush=True)
    os.remove(path)
