"""Exact tests for G8-integer.md. Python standard library only."""
from itertools import combinations
from math import gcd, lcm


def translation(word):
    z = 0
    for i, bit in enumerate(word):
        if bit == '1':
            z = 3*z + (1 << i)
    return z


def past_residue(bits, p):
    assert bits.count('1') >= p
    return translation(bits)*pow(2, -len(bits), 3**p) % (3**p)


def check(w):
    S, R = len(w), w.count('1')
    g = gcd(S, R)
    s, r = S//g, R//g
    v = pow(s, -1, r) if r > 1 else 1
    u = (s*v-1)//r
    assert 0 < u < S and 0 < v < R and S*v-R*u == g
    D = 2**S-3**R
    c = [translation(w)]
    for b in w:
        t, rem = divmod(3**int(b)*c[-1]+int(b)*D, 2)
        assert not rem
        c.append(t)
    assert c.pop() == c[0]
    Q = D//gcd(D,c[0])
    odd = [i for i,b in enumerate(w) if b == '1']
    a = odd + [i+S for i in odd]
    assert all(D//gcd(D,z) == Q for z in c)

    def audit(u, v):
        n = S*v - R*u
        Z = 3**v - 2**u
        q = Q//gcd(Q, Z)
        for odd_only in [False, True]:
            numerator = denominator = 1
            signs = [set() for _ in range(r if odd_only else s)]
            for i in range(R if odd_only else S):
                if odd_only:
                    t, end = a[i], a[i+v]
                    d = end-t-u
                    b, y = c[t]<<max(-d,0), c[end%S]<<max(d,0)
                else:
                    t, end = i, i+u
                    d = v-(w+w)[t:end].count('1')
                    b, y = c[t]*3**max(-d,0), c[end%S]*3**max(d,0)
                assert D//gcd(D,y-b) == q
                assert 3**v*b <= 2**u*y
                assert 3**(R-v)*y <= 2**(S-u)*b
                if n == 0:
                    signs[i % len(signs)].add((y>b)-(y<b))
                numerator *= y
                denominator *= b
            assert numerator == denominator * (2 if odd_only else 3)**n
            if n == 0 and w != w[s:]+w[:s]:
                assert all(row == {-1,1} for row in signs)
        return q

    q = audit(u,v)
    assert gcd(abs(2**s-3**r), abs(3**v-2**u)) == 1
    assert (2**g-1) % (Q//q) == (3**g-1) % (Q//q) == 0
    if g == 1:
        assert q == Q
    else:
        assert lcm(q, audit(s,r)) == Q
    return q != Q


def suffix():
    tail = '11101001001100'
    S,R,u,v = 27,17,19,12
    assert S*v-R*u == 1 and 3**v>2**u
    assert R*2**S < 150*3*(2**S-3**R)
    assert past_residue(tail[-10:],4) == 47
    assert past_residue(tail[:6],4) == 10
    assert (10-9*47)%81 == 73 and 13*149 < 27*73
    assert past_residue(tail,7) == 1505
    words = [''.join('0' if i in z else '1' for i in range(13)) + tail
             for z in combinations(range(13),3)]
    assert all(w[:u].count('1') == 14 for w in words)
    highest = [w for w in words if all(S*w[:j].count('1')>=R*j for j in range(1,S))]
    assert len(words) == 286 and len(highest) == 130
    assert 3**(R*R)>2**(S*R-1)  # R delta < 1
    assert all(translation(w) % (2**S-3**R) for w in words)
    print('suffix completions',len(words),'highest cuts',len(highest))


def run(limit):
    counts = [0,0]
    first = None
    for S in range(3,limit+1):
        for R in range(2,S):
            if 3**R>=2**S:
                break
            for positions in combinations(range(S),R):
                w = ''.join('1' if i in positions else '0' for i in range(S))
                lost = check(w)
                counts[int(gcd(S,R)>1)] += 1
                if lost and first is None:
                    first = w
    print('limit',limit,'coprime',counts[0],'noncoprime',counts[1],
          'first cancellation',first)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    suffix()
    run(16)
    example = '1'*87 + '01' + '0'*51
    D = 2**140-3**88
    assert gcd(D, translation(example)) == 1 and check(example)
    assert gcd(D, 3**17-2**27) == 5
    assert gcd(D, 2**35-3**22) == 2978678759
    print('narrow example (140,88) verified')
