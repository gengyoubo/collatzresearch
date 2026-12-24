"""Parse YAH arctic certificates from proofs/*.log, replay them on the 3x-1
analogue (T': every dynamic rule conjugated by x -> -x, e.g. bd->gd => bd->fd),
and probe what the arctic value "measures" on canonical binary strings c bin(x) d.

No SAT search here (cheap; does not interfere with yah_compare.py).
Usage: python arctic_replay.py <yah-repo>/proofs  [names...]
Arctic values: None = -inf.  Order: x >> y iff x > y or x = y = -inf.
"""
import sys, os, re, itertools, json

NEG = None
def amax(a, b):
    if a is None: return b
    if b is None: return a
    return max(a, b)
def aplus(a, b):
    return None if a is None or b is None else a + b
def ge(a, b):
    return b is None or (a is not None and a >= b)
def gg(a, b):
    return (a is None and b is None) or (a is not None and (b is None or a > b))

def mmul(A, B):
    d = len(A)
    return [[_dot([A[i][k] for k in range(d)], [B[k][j] for k in range(d)]) for j in range(d)] for i in range(d)]
def _dot(u, v):
    s = None
    for x, y in zip(u, v):
        s = amax(s, aplus(x, y))
    return s
def mvec(A, v):
    return [_dot(A[i], v) for i in range(len(A))]

def compose(interp, word):
    """[s1 s2 ... sn] = [s1] o [s2] o ... o [sn]; affine (M, v)."""
    d = len(next(iter(interp.values()))[0])
    M = [[0 if i == j else None for j in range(d)] for i in range(d)]
    v = [None] * d
    for ch in word:  # left to right: (M,v) o (Mc,vc) = (M Mc, M vc + v)
        Mc, vc = interp[ch]
        v = [amax(a, b) for a, b in zip(mvec(M, vc), v)]
        M = mmul(M, Mc)
    return M, v

# ---------------------------------------------------------------- parsing
BR = re.compile(r'[/|\\]')

def parse_row(line, start, l, d):
    """Return (matrix row, vector entry, end index) parsing from position start."""
    i = line.index(next(c for c in line[start:] if c in '/|\\'), start)
    body = line[i + 1:i + 1 + d * (l + 1) - 1]
    row = []
    for k in range(d):
        f = body[k * (l + 1):k * (l + 1) + l].strip()
        row.append(int(f) if f else None)
    j = i + 1 + d * (l + 1)  # position after closing bracket
    k2 = line.index(next(c for c in line[j:] if c in '/|\\'), j)
    vf = line[k2 + 1:k2 + 1 + l].strip()
    return row, (int(vf) if vf else None)

def parse_log(path):
    lines = open(path, encoding='utf-8', errors='replace').read().splitlines()
    rounds, reversed_ = [], False
    i = 0
    system = []
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('Rewriting system'):
            reversed_ = 'reversed' in ln
            system = []
            i += 1
            while i < len(lines) and lines[i].startswith('  '):
                system.append(lines[i].split())
                i += 1
            continue
        if ln.startswith('Remaining strict rules'):
            i += 1
            strict = []
            while i < len(lines) and lines[i].startswith('  '):
                strict.append(tuple(lines[i].split()))
                i += 1
            # system for next round: previous weak rules + remaining strict
            system = [r for r in system if r[1] in ('->=',)] + [list(r) for r in strict]
            continue
        m = re.match(r'Arctic: dimension (\d+), input width (\d+), result width (\d+)', ln)
        if m:
            d, rw = int(m.group(1)), int(m.group(3))
            l = len(str(rw))
            interp = {}
            i += 1
            while i < len(lines) and not lines[i].startswith('[' ) :
                i += 1
            while i < len(lines) and re.match(r'\[[a-z]\]:', lines[i]):
                sym = lines[i][1]
                M, v = [], []
                for r in range(d):
                    row, ve = parse_row(lines[i + r], 4 if r == 0 else 0, l, d)
                    M.append(row); v.append(ve)
                interp[sym] = (M, v)
                i += d + 1
            removed = []
            while i < len(lines) and not lines[i].startswith('Relatively'):
                i += 1
            i += 1
            while i < len(lines) and lines[i].startswith('  '):
                removed.append(lines[i].split()[0] + '->' + lines[i].split()[2])
                i += 1
            rounds.append(dict(dim=d, interp=interp, system=[list(r) for r in system],
                               reversed=reversed_, removed=removed))
            continue
        i += 1
    return rounds

# ---------------------------------------------------------------- 3x-1 transform
BIN = {'a': 0, 'b': 1}; TER = {'e': 0, 'f': 1, 'g': 2}; TINV = 'efg'

def pattern(s):
    A, B, rad = 1, 0, []
    for ch in s:
        if ch in BIN: A, B = 2 * A, 2 * B + BIN[ch]; rad.append(2)
        else: A, B = 3 * A, 3 * B + TER[ch]; rad.append(3)
    return A, B, rad

def encode(B, rad):
    out = []
    for r in reversed(rad):
        dg = B % r; B //= r
        out.append('ab'[dg] if r == 2 else TINV[dg])
    assert B == 0
    return ''.join(reversed(out))

def conj(lhs, rhs):
    if not (lhs.endswith('d') and rhs.endswith('d')) or lhs.startswith('c'):
        return lhs, rhs
    L, R = lhs[:-1], rhs[:-1]
    j = len(L); r = int(''.join(str(BIN[c]) for c in L), 2) if L else 0
    A, B, rad = pattern(R)
    K = 2 ** j * B - A * r
    rp = (-r) % 2 ** j
    Bp, rem = divmod(A * rp - K, 2 ** j)
    assert rem == 0
    Lp = format(rp, f'0{j}b').replace('0', 'a').replace('1', 'b') if j else ''
    return Lp + 'd', encode(Bp, rad) + 'd'

def check_round(rd, prime):
    out = []
    for lhs, arrow, rhs in rd['system']:
        if prime:
            if rd['reversed']:
                l2, r2 = conj(lhs[::-1], rhs[::-1]); lhs, rhs = l2[::-1], r2[::-1]
            else:
                lhs, rhs = conj(lhs, rhs)
        Ml, vl = compose(rd['interp'], lhs); Mr, vr = compose(rd['interp'], rhs)
        weak = all(ge(Ml[i][j], Mr[i][j]) for i in range(len(Ml)) for j in range(len(Ml))) and all(ge(a, b) for a, b in zip(vl, vr))
        strict = weak and all(gg(Ml[i][j], Mr[i][j]) for i in range(len(Ml)) for j in range(len(Ml))) and all(gg(a, b) for a, b in zip(vl, vr))
        out.append((lhs + arrow + rhs, weak, strict))
    return out

def top_value(interp, word):
    M, v = compose(interp, word)
    d = len(M)
    x0 = [0] + [None] * (d - 1)
    return amax(mvec(M, x0)[0], v[0])

def bin_word(x):  # c = leading 1, binary digits after it, then d
    return 'c' + format(x, 'b')[1:].replace('0', 'a').replace('1', 'b') + 'd'

if __name__ == '__main__':
    pdir = sys.argv[1]
    names = sys.argv[2:] or ['collatz-T-06', 'collatz-T-07', 'collatz-T-08', 'collatz-T-11', 'collatz-C-6mod8', 'farkas']
    for nm in names:
        rounds = parse_log(os.path.join(pdir, nm + '.log'))
        print(f'=== {nm}: {len(rounds)} arctic rounds')
        for k, rd in enumerate(rounds):
            orig = check_round(rd, False)
            assert all(w for _, w, _ in orig), ('parse error', nm, k, [o for o in orig if not o[1]])
            pr = check_round(rd, True)
            changed = [o for o, p in zip(orig, pr) if o[0] != p[0]]
            fails = [p[0] for p in pr if not p[1]]
            lost = [p[0] for o, p in zip(orig, pr) if o[2] and p[1] and not p[2]]
            print(f' round {k+1} dim {rd["dim"]} removes {rd["removed"]}; rev={rd["reversed"]}')
            print(f'   changed rules on T\': {[p[0] for o,p in zip(orig,pr) if o[0]!=p[0]]}')
            print(f'   T\' weak-orientation failures: {fails}; strictness lost: {lost}')
            if not rd['reversed'] and nm.startswith('collatz-T'):
                vals = [(x, top_value(rd['interp'], bin_word(x))) for x in range(1, 2 ** 11)]
                feats = []
                for x, v in vals:
                    s = format(x, 'b')[1:]
                    feats.append((x, v, len(s), s.count('1'), len(s) - len(s.rstrip('0')), len(s) - len(s.rstrip('1'))))
                # describe: is value a function of (len, popcount)? max over x of value-len
                diffs = sorted({v - n for _, v, n, *_ in feats if v is not None})
                print(f'   top value on c bin(x) d, x<2^11: value-#bits in {diffs[:8]}{"..." if len(diffs)>8 else ""};'
                      f' examples {[(x, v) for x, v, *_ in feats[:12]]}')
