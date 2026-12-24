"""T vs T' comparison for the Yolcu-Aaronson-Heule (YAH) Collatz rewriting proofs.

T' is the 3x-1 analogue.  3x-1 on the positive integers is conjugate (x -> -x)
to 3x+1 on the negative integers, so each dynamic rule
    x = 2^j Y + r  ->  A Y + B          (x -> (A x + K)/2^j, K = 2^j B - A r)
becomes
    x = 2^j Y + r' ->  A Y + B'         (r' = -r mod 2^j, B' = (A r' - K)/2^j)
with the same right-hand digit pattern.  Digit-shuffle rules (A-rules) and
left-end rules (c...) do not involve the constant and are kept.  On collatz-T
this changes exactly one rule: bd -> gd  becomes  bd -> fd.

For every problem of YAH's proofs.sh this script
  1. reproduces the proof of P (pysat CaDiCaL in-process, no external binary);
  2. builds P' and replays P's certificate (round by round) on P';
  3. searches P' for a reachable loop containing a strict step (a rigorous
     non-termination witness);
  4. tries to prove P' independently with the same parameters.

Symbols (ASCII as in the YAH repo): a,b = binary 0,1; e,f,g = ternary 0,1,2;
c = left end (implicit leading 1 bit); d = right end.

Usage: python yah_compare.py <path-to-rewriting-collatz-repo> [problem ...]
"""
import sys
import os
import re
import time
import json
import threading
from argparse import Namespace
from itertools import product

YAH = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(YAH, 'prover'))

import rules  # noqa: E402
from natural import NaturalDecoder  # noqa: E402
from arctic import ArcticDecoder  # noqa: E402
from tropical import TropicalDecoder  # noqa: E402
import main as yahmain  # noqa: E402
from pysat.solvers import Cadical153  # noqa: E402

BIN = {'a': 0, 'b': 1}
TER = {'e': 0, 'f': 1, 'g': 2}
TER_INV = {0: 'e', 1: 'f', 2: 'g'}
LINE = re.compile(r'^(\S+)\s+(\S*->\S*)\s+(\S+)$')

# ---------------------------------------------------------------- transform


def value_pattern(s):
    """RHS digit string (no d) -> (A, B, radix list)."""
    A, B, rad = 1, 0, []
    for ch in s:
        if ch in BIN:
            A, B = 2 * A, 2 * B + BIN[ch]
            rad.append(2)
        elif ch in TER:
            A, B = 3 * A, 3 * B + TER[ch]
            rad.append(3)
        else:
            raise ValueError(f'unexpected symbol {ch!r} in dynamic rule')
    return A, B, rad


def encode_pattern(B, rad):
    out = []
    for r in reversed(rad):
        dgt = B % r
        B //= r
        out.append(('a', 'b')[dgt] if r == 2 else TER_INV[dgt])
    assert B == 0
    return ''.join(reversed(out))


def transform_rule(lhs, rhs):
    """Return the 3x-1 analogue of one rule (strings), or the rule unchanged."""
    if not (lhs.endswith('d') and rhs.endswith('d')) or lhs.startswith('c'):
        return lhs, rhs, None
    L, R = lhs[:-1], rhs[:-1]
    if any(ch not in BIN for ch in L):
        raise ValueError(f'non-binary LHS {lhs}')
    j = len(L)
    r = int(''.join(str(BIN[ch]) for ch in L), 2) if j else 0
    A, B, rad = value_pattern(R)
    K = 2 ** j * B - A * r
    rp = (-r) % (2 ** j)
    num = A * rp - K
    assert num % (2 ** j) == 0
    Bp = num // (2 ** j)
    if not (0 <= Bp < A):
        return None, None, f'carry needed: {lhs}->{rhs} gives B\'={Bp} (A={A})'
    Lp = ''.join('ab'[int(ch)] for ch in format(rp, f'0{j}b')) if j else ''
    return Lp + 'd', encode_pattern(Bp, rad) + 'd', None


def transform_file(src, dst):
    out, notes = [], []
    with open(src) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith('//'):
                continue
            m = LINE.match(s)
            lhs, arrow, rhs = m.groups()
            l2, r2, note = transform_rule(lhs, rhs)
            if note:
                notes.append(note)
                l2, r2 = lhs, rhs
            if (l2, r2) != (lhs, rhs):
                notes.append(f'{lhs} {arrow} {rhs}   =>   {l2} {arrow} {r2}')
            out.append(f'{l2} {arrow} {r2}')
    with open(dst, 'w') as f:
        f.write('\n'.join(out) + '\n')
    return notes

# ---------------------------------------------------------------- prover


def mkargs(kind, d, rw, any_=False, iw=None, nw=0):
    return Namespace(interpretation=kind, dimension=d, resultwidth=rw - 1,
                     inputwidth=(iw - 1) if iw else None, negwidth=nw,
                     removeany=any_, marktop=None, markbot=None,
                     no_print=True, printtex=False, printascii=True,
                     outfile=None, testfile=None, spaced=False)


def load(path):
    system = rules.parserules(path, False)
    for i, r in enumerate(system.rules):
        r.idx = i
    return system


def decoder(system, E, args):
    cls = {'natural': NaturalDecoder, 'arctic': ArcticDecoder,
           'tropical': TropicalDecoder}[args.interpretation]
    if args.interpretation == 'arctic':
        return cls(E.full if E else system.full, system.symbols, E.variables if E else {},
                   args.dimension, args.resultwidth, args.negwidth, args.removeany, True)
    return cls(E.full if E else system.full, system.symbols, E.variables if E else {},
               args.dimension, args.resultwidth, args.removeany, True)


def relate(D, r, interp, kind):
    """(weak_ok, strict) for rule r under interp, without sys.exit."""
    L = D.interpret(r.left, interp)
    R = D.interpret(r.right, interp)
    LM, Lv = L
    RM, Rv = R
    d = LM.shape[0]
    ge = (all(LM[i, j] >= RM[i, j] for i, j in product(range(d), range(d))) and
          ((Lv is None or Rv is None) or all(Lv[i] >= Rv[i] for i in range(d))))
    if not ge:
        return False, False
    if kind == 'natural':
        return True, bool(Lv[0] > Rv[0])
    if kind == 'arctic':
        gt = lambda x, y: x > y or x == 0 == y  # noqa: E731
    else:  # tropical: same convention as tropical.py
        gt = lambda x, y: x > y or x == 0 == y  # noqa: E731
    strict = (all(gt(LM[i, j], RM[i, j]) for i, j in product(range(d), range(d))) and
              ((Lv is None or Rv is None) or all(gt(Lv[i], Rv[i]) for i in range(d))))
    return True, bool(strict)


def solve(clauses, nvars, timeout):
    s = Cadical153(bootstrap_with=clauses)
    timer = threading.Timer(timeout, s.interrupt)
    timer.start()
    try:
        res = s.solve_limited(expect_interrupt=True)
        model = s.get_model() if res else None
    finally:
        timer.cancel()
        s.delete()
    if res is None:
        return 'UNK', None
    if not res:
        return 'UNSAT', None
    m = [None] + [False] * nvars
    for lit in model:
        if abs(lit) <= nvars:
            m[abs(lit)] = lit > 0
    return 'SAT', m


def prove(path, args, timeout=300, maxrounds=30):
    """Return (status, rounds); a round is (interp, removed rule idx list)."""
    system = load(path)
    rounds = []
    while any(r.strict for r in system.rules):
        if len(rounds) >= maxrounds:
            return 'ROUNDS', rounds
        E = yahmain.encode(system, args)
        st, model = solve(E.clauses, len(E.variables), timeout)
        if st != 'SAT':
            return st, rounds
        D = decoder(system, E, args)
        interp = D.parseinterp(model)
        removed = []
        for r in system.rules:
            w, s = relate(D, r, interp, args.interpretation)
            assert w, f'certificate does not weakly orient {r}'
            if s and (system.full or r.top):
                removed.append(r.idx)
        if not removed:
            return 'STUCK', rounds
        rounds.append((interp, removed))
        system.rules = [r for r in system.rules if r.idx not in removed]
        system.symbols = set((x,) for xs in ((r.left + r.right) for r in system.rules) for x in xs)
    return 'QED', rounds


def replay(path, args, rounds):
    """Replay P's rounds on P'.  Returns (ok, report)."""
    system = load(path)
    for k, (interp, removed) in enumerate(rounds):
        D = decoder(system, None, args)
        missing = [s for s in system.symbols if s not in interp]
        if missing:
            return False, f'round {k + 1}: symbols {missing} not interpreted'
        bad, nonstrict = [], []
        for r in system.rules:
            w, s = relate(D, r, interp, args.interpretation)
            if not w:
                bad.append(str(r))
            elif r.idx in removed and not s:
                nonstrict.append(str(r))
        if bad or nonstrict:
            msg = f'round {k + 1}/{len(rounds)} fails on P\''
            if bad:
                msg += f'; not weakly oriented: {bad}'
            if nonstrict:
                msg += f'; no longer strict: {nonstrict}'
            return False, msg
        system.rules = [r for r in system.rules if r.idx not in removed]
    return True, 'all rounds transfer'

# ---------------------------------------------------------------- loop search


def parse_raw(path):
    rs = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith('//'):
                continue
            lhs, arrow, rhs = LINE.match(s).groups()
            strict = '=' not in arrow
            pos = 'left' if arrow.startswith('|') else ('right' if arrow.endswith('|') else 'any')
            rs.append((lhs, rhs, strict, pos))
    return rs


def num_to_string(n):
    b = bin(n)[3:]  # drop leading 1 (encoded by c)
    return 'c' + ''.join('ab'[int(ch)] for ch in b) + 'd'


def succ(s, rs):
    for lhs, rhs, strict, pos in rs:
        if pos == 'left':
            if s.startswith(lhs):
                yield rhs + s[len(lhs):], strict
        elif pos == 'right':
            if s.endswith(lhs):
                yield s[:len(s) - len(lhs)] + rhs, strict
        else:
            i = s.find(lhs)
            while i >= 0:
                yield s[:i] + rhs + s[i + len(lhs):], strict
                i = s.find(lhs, i + 1)


def find_loop(path, starts, maxlen=40, maxnodes=200000):
    """Explore from start strings; return a strict cycle witness or None."""
    rs = parse_raw(path)
    graph, seen, todo = {}, set(starts), list(starts)
    while todo and len(seen) < maxnodes:
        s = todo.pop()
        graph[s] = []
        for t, strict in succ(s, rs):
            if len(t) > maxlen:
                continue
            graph[s].append((t, strict))
            if t not in seen:
                seen.add(t)
                todo.append(t)
    # Tarjan SCC (iterative)
    index, low, onst, st, comp, cnt = {}, {}, set(), [], {}, [0]
    for v0 in graph:
        if v0 in index:
            continue
        stack = [(v0, iter(graph.get(v0, [])))]
        index[v0] = low[v0] = cnt[0]
        cnt[0] += 1
        st.append(v0)
        onst.add(v0)
        while stack:
            v, it = stack[-1]
            for w, _ in it:
                if w not in graph:
                    continue
                if w not in index:
                    index[w] = low[w] = cnt[0]
                    cnt[0] += 1
                    st.append(w)
                    onst.add(w)
                    stack.append((w, iter(graph.get(w, []))))
                    break
                elif w in onst:
                    low[v] = min(low[v], index[w])
            else:
                stack.pop()
                if stack:
                    low[stack[-1][0]] = min(low[stack[-1][0]], low[v])
                if low[v] == index[v]:
                    while True:
                        w = st.pop()
                        onst.discard(w)
                        comp[w] = v
                        if w == v:
                            break
    for v, es in graph.items():
        for w, strict in es:
            if strict and w in comp and comp.get(v) == comp.get(w):
                return v, w
    return None

# ---------------------------------------------------------------- driver

PROBLEMS = [  # from YAH proofs.sh: (file, kind, d, rw, any)
    ('collatz-T-01', 'natural', 3, 4, True),
    ('collatz-T-02', 'natural', 1, 2, True),
    ('collatz-T-03', 'natural', 4, 2, True),
    ('collatz-T-04', 'natural', 1, 3, True),
    ('collatz-T-05', 'natural', 1, 2, True),
    ('collatz-T-06', 'arctic', 3, 4, True),
    ('collatz-T-07', 'arctic', 4, 3, True),
    ('collatz-T-08', 'arctic', 2, 5, True),
    ('collatz-T-09', 'natural', 2, 2, True),
    ('collatz-T-10', 'natural', 3, 3, True),
    ('collatz-T-11', 'arctic', 4, 3, True),
    ('collatz-C-0mod4', 'natural', 3, 4, False),
    ('collatz-C-2mod4', 'natural', 2, 4, False),
    ('collatz-T-1mod4', 'natural', 2, 4, True),
    ('collatz-T-3mod4', 'natural', 3, 5, True),
    ('collatz-C-2mod8', 'natural', 3, 4, True),
    ('collatz-C-4mod8', 'natural', 3, 4, True),
    ('collatz-C-6mod8', 'arctic', 3, 12, True),
    ('collatz-T-3mod8', 'natural', 3, 11, True),
    ('collatz-T-1or5mod8', 'natural', 2, 4, True),
    ('collatz-T-1or7mod8', 'natural', 3, 7, True),
]

CYCLES_3XM1 = [5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]


def main():
    outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'yah_out')
    os.makedirs(outdir, exist_ok=True)
    only = set(sys.argv[2:])
    results = []
    for name, kind, d, rw, any_ in PROBLEMS:
        if only and name not in only:
            continue
        src = os.path.join(YAH, 'relative', name + '.srs')
        dst = os.path.join(outdir, name + "-prime.srs")
        notes = transform_file(src, dst)
        args = mkargs(kind, d, rw, any_)
        rec = {'problem': name, 'params': f'{kind} d={d} rw={rw}' + (' any' if any_ else ''),
               'changed_rules': notes}
        t0 = time.time()
        st, rounds = prove(src, args)
        rec['P_status'] = st
        rec['P_rounds'] = len(rounds)
        rec['P_time'] = round(time.time() - t0, 2)
        if st == 'QED' and notes:
            ok, msg = replay(dst, args, rounds)
            rec['replay_on_Pprime'] = msg
            rec['certificate_transfers'] = ok
        elif st == 'QED':
            rec['replay_on_Pprime'] = 'P\' identical to P'
            rec['certificate_transfers'] = True
        starts = [num_to_string(n) for n in CYCLES_3XM1] + ['cd', 'cbd', 'cad']
        loop = find_loop(dst, starts) if notes else None
        rec['Pprime_loop'] = list(loop) if loop else None
        if notes and not loop:
            t0 = time.time()
            st2, r2 = prove(dst, args, timeout=300)
            rec['Pprime_status_same_params'] = st2
            rec['Pprime_time'] = round(time.time() - t0, 2)
            found = None
            if st2 != 'QED':
                for k2, d2, rw2 in product(('natural', 'arctic'), range(1, 5), range(2, 7)):
                    st3, _ = prove(dst, mkargs(k2, d2, rw2, any_), timeout=20)
                    if st3 == 'QED':
                        found = f'{k2} d={d2} rw={rw2}'
                        break
            else:
                found = rec['params']
            rec['Pprime_grid_proof'] = found
        results.append(rec)
        print(json.dumps(rec, ensure_ascii=False), flush=True)
    with open(os.path.join(outdir, 'results.json'), 'w', encoding='utf-8') as f:
        json.dump(results, f, ensure_ascii=False, indent=1)


if __name__ == '__main__':
    main()
