"""Try to prove 3x-1 versions (same-class and conjugate) of YAH residue problems.

Each attempt runs in a child process with a hard wall-clock limit (pysat's
CaDiCaL ignores interrupts, so the in-process timer of yah_compare.py does not fire).
Usage: python prove_3xm1.py <repo> <yah_compare.py dir>
"""
import sys, os, json, subprocess, tempfile

REPO, CMPDIR = sys.argv[1], sys.argv[2]
HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
SH = ['ae ->= ea', 'af ->= eb', 'ag ->= fa', 'be ->= fb', 'bf ->= ga', 'bg ->= gb',
      'ce ->= cb', 'cf ->= caa', 'cg ->= cab']
BV = {'a': 0, 'b': 1}
TER = 'efg'


def enc(B, rad):
    out = []
    for r in reversed(rad):
        d = B % r; B //= r
        out.append('ab'[d] if r == 2 else TER[d])
    assert B == 0
    return ''.join(reversed(out))


def rule3xm1(lhs_bits, rad, mode):
    """3x-1 step on class lhs_bits; rhs uses radix list rad (left to right)."""
    j = len(lhs_bits); r = int(''.join(str(BV[c]) for c in lhs_bits), 2)
    A = 1
    for x in rad:
        A *= x
    if r % 2 == 0:
        raise ValueError
    B = (3 * r - 1) // 2 if mode == 'T' else 3 * r - 1
    assert A == (3 * 2 ** (j - 1) if mode == 'T' else 3 * 2 ** j)
    return '%sd ->| %sd' % (lhs_bits, enc(B, rad))


def rad_of(s):
    return [2 if c in 'ab' else 3 for c in s]


T8 = {1: ('aab', 'eba'), 3: ('abb', 'fab'), 5: ('bab', 'gaa'), 7: ('bbb', 'gbb')}
T4 = {1: ('ab', 'fa'), 3: ('bb', 'gb')}


def todd(keep, table, minus):
    rules = ['ad ->| d']
    for k in keep:
        l, r = table[k]
        rules.append(rule3xm1(l, rad_of(r), 'T') if minus else '%sd ->| %sd' % (l, r))
    return rules + SH


def conj(keep, m):
    return sorted(set((-k) % m for k in keep))


PROBS = []
for name, keep, table, m, kind, d, rw in [
        ('T-1mod4', [3], T4, 4, 'natural', 2, 4),
        ('T-3mod4', [1], T4, 4, 'natural', 3, 5),
        ('T-3mod8', [1, 5, 7], T8, 8, 'natural', 3, 11),
        ('T-1or5mod8', [3, 7], T8, 8, 'natural', 2, 4),
        ('T-1or7mod8', [3, 5], T8, 8, 'natural', 3, 7)]:
    PROBS.append((name + "'same", todd(keep, table, True), kind, d, rw))
    PROBS.append((name + "'conj", todd(conj(keep, m), table, True), kind, d, rw))
    PROBS.append((name + "'conj+1", todd(conj(keep, m), table, True), kind, d + 1, rw))

CHILD = r'''
import sys, json
sys.argv = ['x', %r]
sys.path.insert(0, %r)
import yah_compare as Y
args = Y.mkargs(%r, %d, %d, True)
st, rounds = Y.prove(%r, args, timeout=10**6)
print(json.dumps({'status': st, 'rounds': len(rounds)}))
'''


def main(limit=60):
    res = []
    for name, rules, kind, d, rw in PROBS:
        fd, path = tempfile.mkstemp(suffix='.srs', dir=HERE); os.close(fd)
        open(path, 'w').write('\n'.join(rules) + '\n')
        code = CHILD % (REPO, CMPDIR, kind, d, rw, path)
        try:
            p = subprocess.run([PY, '-W', 'ignore', '-c', code], capture_output=True, text=True,
                               timeout=limit, cwd=CMPDIR)
            lines = [l for l in p.stdout.splitlines() if l.startswith('{')]
            out = json.loads(lines[-1]) if lines else {'status': 'ERR', 'err': p.stderr[-300:]}
        except subprocess.TimeoutExpired:
            out = {'status': 'TIMEOUT>%ds' % limit}
        out.update(problem=name, params='%s d=%d rw=%d' % (kind, d, rw),
                   strict=[r for r in rules if '->|' in r])
        print(json.dumps(out), flush=True)
        res.append(out)
        os.remove(path)
    json.dump(res, open(os.path.join(HERE, 'prove_3xm1_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
