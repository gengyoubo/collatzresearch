"""Two-layer (and L-layer) transitions of the signed_lower.md automaton.
State A=(A0,A1,A2), min 1, entries powers of 3 with max <= 3^L.
For bits v: raw_i=A_i*3^(1-v_i), d=min raw, A'=raw/d, J=sum l_i A_i v_i, l=(1,-2,1).
Integer step: 2d I' = 3I + J, legal iff I = v0+v2 mod 2 and 2d | 3I+J."""
from itertools import product
L_ = (1, -2, 1)
def states(L=1):
    out = []
    for e in product(range(L+1), repeat=3):
        if min(e) == 0:
            out.append(tuple(3**k for k in e))
    return out
def transitions(L=1):
    T = {}
    for a in states(L):
        lst = []
        for v in product((0, 1), repeat=3):
            raw = [x*3**(1-b) for x, b in zip(a, v)]
            d = min(raw)
            b = tuple(x//d for x in raw)
            if max(b) > 3**L:
                continue
            J = sum(c*x*u for c, x, u in zip(L_, a, v))
            lst.append((v, d, b, J))
        T[a] = lst
    return T
if __name__ == '__main__':
    T = transitions(1)
    print(len(T), sum(len(x) for x in T.values()))
    for a, l in T.items():
        for v, d, b, J in l:
            print(a, v, 'd=', d, '->', b, 'J=', J)
