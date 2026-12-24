"""Semantic audit of the YAH relative problems (repo `relative/`) for 3x+1 vs 3x-1.

For every residue-class problem P (strict rules = top rules `l d ->| r d` with a
binary LHS, weak rules = digit shuffles + left-end rules) the termination of P is
equivalent to: the partial integer map M_P has no infinite orbit on Z_{>0}, where
    n = D(2^j x + r), x >= 1   |->   D(A x + B)
(D = identity for T/C, D(x) = 2x+1 for S; x >= 1 is the "floor": the left marker
contributes the leading 1-bit).  Proof sketch: shuffles preserve value and
terminate; strings without the left marker c lose a binary digit on every dynamic
step; segments separated by c are independent (YAH Lemma 3.16 / type introduction).

Two 3x-1 readings are computed:
  conj : P' = conjugate under n -> -n (classes r -> -r, or bitwise complement for S);
         P' terminates  <=>  no infinite orbit of the 3x+1 map on Z_{<0} avoiding
         the removed classes.  (This is what yah_compare.py builds, except for S.)
  same : same residue classes, dynamic step replaced by the 3x-1 step (T/C only).

For the T-0k problems (SN of left-end rules relative to T minus one rule) the
3x-1 version replaces `bd ->= gd` by `bd ->= fd`, and we search the finite string
graph reachable from the 3x-1 cycles for a loop through a strict (c-) step.

Usage: python rel_3xm1.py <repo>
"""
import sys, os, re, json
from collections import defaultdict

REPO = sys.argv[1]
REL = os.path.join(REPO, 'relative')
LINE = re.compile(r'^(\S+)\s+(\S*->\S*)\s+(\S+)$')
BV = {'a': 0, 'b': 1}
TV = {'e': 0, 'f': 1, 'g': 2}


def parse(path):
    out = []
    for s in open(path):
        s = s.strip()
        if not s:
            continue
        l, arr, r = LINE.match(s).groups()
        out.append((l, arr, r))
    return out


def pattern(s):
    A, B = 1, 0
    for ch in s:
        if ch in BV:
            A, B = 2 * A, 2 * B + BV[ch]
        else:
            A, B = 3 * A, 3 * B + TV[ch]
    return A, B


# ----------------------------------------------------------------- integer maps

def T(n, s):   # s = +1 or -1
    return n // 2 if n % 2 == 0 else (3 * n + s) // 2


def C(n, s):
    return n // 2 if n % 2 == 0 else 3 * n + s


def make_rules(rules, S_mode):
    """List of (j, r, A, B) for strict top rules with binary LHS."""
    out = []
    for l, arr, r in rules:
        if arr != '->|':
            continue
        L, R = l[:-1], r[:-1]
        assert all(ch in BV for ch in L), l
        j = len(L)
        rr = int(''.join(str(BV[c]) for c in L), 2) if j else 0
        A, B = pattern(R)
        out.append((j, rr, A, B))
    return out


def Dinv(n, S_mode):
    if not S_mode:
        return n
    if n % 2 == 0:
        return None
    return (n - 1) // 2   # floor division ok for negatives (n odd)


def D(m, S_mode):
    return 2 * m + 1 if S_mode else m


def M_ext(n, rl, S_mode, floor):
    """All images of n (n may be negative when floor=False)."""
    m = Dinv(n, S_mode)
    if m is None:
        return []
    res = []
    for j, r, A, B in rl:
        if (m - r) % (2 ** j):
            continue
        x = (m - r) // (2 ** j)
        if floor and x < 1:
            continue
        res.append(D(A * x + B, S_mode))
    return res


def M_conj(n, rl, S_mode):
    # string floor for P': D^{-1}(n) = 2^j x' + r', x' >= 1  <=>  D^{-1}(n) >= 2^j
    m = Dinv(n, S_mode)
    if m is None:
        return []
    res = []
    for j, r, A, B in rl:
        if m < 2 ** j:
            continue
        for y in M_ext(-n, [(j, r, A, B)], S_mode, False):
            res.append(-y)
    return res


def rule_kind(rl, S_mode):
    if S_mode:
        return None
    kinds = set()
    for j, r, A, B in rl:
        for x in range(1, 6):
            n = 2 ** j * x + r
            img = A * x + B
            if n % 2 == 0 and img == n // 2:
                pass
            elif img == T(n, 1):
                kinds.add('T')
            elif img == C(n, 1):
                kinds.add('C')
            else:
                kinds.add('?')
    return kinds


def M_same(n, rl, S_mode, kind):
    res = []
    for j, r, A, B in rl:
        if n >= 2 ** j + r and (n - r) % (2 ** j) == 0:
            res.append(T(n, -1) if kind == 'T' else C(n, -1))
    return res


def orbit_scan(f, N, big=10 ** 14, maxsteps=20000):
    """Return cycles (as sorted tuples) and suspicious starts."""
    cycles, susp = set(), []
    done = {}
    for n0 in range(1, N + 1):
        path, pos, n = [], {}, n0
        status = None
        while True:
            if n in done:
                status = done[n]; break
            if n in pos:
                cyc = tuple(path[pos[n]:])
                cycles.add(tuple(sorted(cyc)))
                status = 'cyc'; break
            imgs = f(n)
            if not imgs:
                status = 'stop'; break
            if len(imgs) > 1:
                raise RuntimeError('overlapping rules at %d' % n)
            pos[n] = len(path); path.append(n)
            n = imgs[0]
            if n > big or len(path) > maxsteps:
                status = 'big'; susp.append(n0); break
        for p in path:
            done[p] = status
    return sorted(cycles), susp


# ----------------------------------------------------------------- string search

def parse_sys(rules):
    return [(l, r, arr) for l, arr, r in rules]


def succs(s, rs):
    out = []
    for l, r, arr in rs:
        strict = arr in ('->', '|->', '->|')
        if arr.startswith('|'):           # left end
            if s.startswith(l):
                out.append((r + s[len(l):], strict))
        elif arr.endswith('|'):           # right end
            if s.endswith(l):
                out.append((s[:len(s) - len(l)] + r, strict))
        else:
            i = s.find(l)
            while i != -1:
                out.append((s[:i] + r + s[i + len(l):], strict))
                i = s.find(l, i + 1)
    return out


def tostr(n):
    return 'c' + ''.join('ab'[int(ch)] for ch in bin(n)[3:]) + 'd'


def find_loop(rs, starts, maxlen=40, maxnodes=300000):
    seen, edges, stack = set(starts), defaultdict(list), list(starts)
    while stack and len(seen) < maxnodes:
        s = stack.pop()
        for t, st in succs(s, rs):
            if len(t) > maxlen:
                continue
            edges[s].append((t, st))
            if t not in seen:
                seen.add(t); stack.append(t)
    # Tarjan SCC (iterative)
    index, low, onst, st_, comp, idx = {}, {}, set(), [], {}, [0]
    for v0 in list(seen):
        if v0 in index:
            continue
        work = [(v0, 0)]
        while work:
            v, i = work.pop()
            if i == 0:
                index[v] = low[v] = idx[0]; idx[0] += 1; st_.append(v); onst.add(v)
            recurse = False
            es = edges.get(v, [])
            while i < len(es):
                w = es[i][0]; i += 1
                if w not in index:
                    work.append((v, i)); work.append((w, 0)); recurse = True; break
                elif w in onst:
                    low[v] = min(low[v], index[w])
            if recurse:
                continue
            if low[v] == index[v]:
                while True:
                    w = st_.pop(); onst.discard(w); comp[w] = v
                    if w == v:
                        break
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
    for v in seen:
        for w, st in edges.get(v, []):
            if st and comp.get(w) == comp.get(v):
                return v, len(seen)
    return None, len(seen)


def all_strings(vals, vmax=None):
    vmax = vmax or max(vals)
    out, frontier = [], [('c', 1)]
    while frontier:
        nxt = []
        for w, v in frontier:
            if v in vals:
                out.append(w + 'd')
            for ch, f in (('a', lambda v: 2*v), ('b', lambda v: 2*v+1), ('e', lambda v: 3*v),
                          ('f', lambda v: 3*v+1), ('g', lambda v: 3*v+2)):
                u = f(v)
                if u <= vmax:
                    nxt.append((w + ch, u))
        frontier = nxt
    return out


CYC5 = [5, 7, 10]
CYC17 = [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]


SH = ['ae ->= ea', 'af ->= eb', 'ag ->= fa', 'be ->= fb', 'bf ->= ga', 'bg ->= gb',
      'ce ->= cb', 'cf ->= caa', 'cg ->= cab']
TODD8 = {1: 'aabd ->| ebad', 3: 'abbd ->| fabd', 5: 'babd ->| gaad', 7: 'bbbd ->| gbbd'}
CEV8 = {0: 'aaad ->| aad', 2: 'abad ->| abd', 4: 'baad ->| bad', 6: 'bbad ->| bbd'}
SDYN = {1: 'aad ->| ed', 5: 'bad ->| d', 3: 'bd ->| gd'}


def mk(lines):
    return [LINE.match(x).groups() for x in lines]


def synthetic():
    out = []
    for name, keep in [('OPEN-T-1mod8', [3, 5, 7]), ('OPEN-T-5mod8', [1, 3, 7]),
                       ('OPEN-T-7mod8', [1, 3, 5]), ('OPEN-T-5or7mod8', [1, 3])]:
        out.append((name, mk(['ad ->| d'] + [TODD8[k] for k in keep] + SH)))
    out.append(('OPEN-C-0mod8', mk([CEV8[k] for k in (2, 4, 6)] + ['bd ->| gad'] + SH)))
    out.append(('OPEN-collatz-S1', mk([SDYN[5], SDYN[3]] + SH)))
    out.append(('OPEN-collatz-S2', mk([SDYN[1], SDYN[3]] + SH)))
    out.append(('FULL-collatz-S', mk([SDYN[1], SDYN[5], SDYN[3]] + SH)))
    out.append(('FULL-collatz-T', mk(['ad ->| d', 'bd ->| gd'] + SH)))
    out.append(('FULL-collatz-C8', mk(list(CEV8.values()) + ['bd ->| gad'] + SH)))
    return out


def main():
    out = []
    files = sorted(f for f in os.listdir(REL) if f.startswith('collatz-'))
    items = [(fn[:-4], parse(os.path.join(REL, fn))) for fn in files] + synthetic()
    for name, rules in items:
        rec = {'problem': name}
        if any(a == '->|' for _, a, _ in rules):
            S_mode = 'collatz-S' in name
            rl = make_rules(rules, S_mode)
            kinds = rule_kind(rl, S_mode)
            rec['strict'] = ['%s->|%s' % (l, r) for l, a, r in rules if a == '->|']
            rec['kind'] = sorted(kinds) if kinds else 'S'
            N = 200000
            cyc, susp = orbit_scan(lambda n: M_ext(n, rl, S_mode, True), N)
            rec['plus1_cycles'] = cyc; rec['plus1_susp'] = susp[:5]
            cyc, susp = orbit_scan(lambda n: M_conj(n, rl, S_mode), N)
            rec['conj_cycles'] = cyc; rec['conj_susp'] = susp[:5]
            if kinds is not None and (kinds <= {'T'} or kinds <= {'C'}):
                k = 'C' if 'C' in kinds else 'T'
                cyc, susp = orbit_scan(lambda n: M_same(n, rl, S_mode, k), N)
                rec['same_cycles'] = cyc; rec['same_susp'] = susp[:5]
        else:
            # T-0k: strict = left-end rules; 3x-1 version swaps bd->gd for bd->fd
            rs = parse_sys(rules)
            rsm = [(l, 'fd' if (l, r) == ('bd', 'gd') else r, a) for l, r, a in rs]
            rec['strict'] = ['%s%s%s' % (l, a, r) for l, r, a in rs if a != '->=']
            starts = all_strings(set(CYC5 + CYC17))
            w, nodes = find_loop(rsm, starts)
            rec['minus1_loop_witness'] = w; rec['minus1_nodes'] = nodes
            w2, nodes2 = find_loop(rs, [tostr(n) for n in range(1, 200)])
            rec['plus1_loop_witness'] = w2
        out.append(rec)
        print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rel_3xm1_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
