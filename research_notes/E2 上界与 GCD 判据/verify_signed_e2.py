"""Exact certificates for the signed E2 lower bound. Run python -B verify_signed_e2.py."""
from fractions import Fraction as F
from itertools import product
from verify_log_e2 import log_bounds


def potential(a):
    return F(39 if sum(a) == 7 else 25, 24)


def verify_transitions():
    total = tight = 0
    down = []
    for a in product((1, 3), repeat=3):
        if min(a) != 1:
            continue
        for w in product((0, 1), repeat=3):
            raw = [x * 3**(1-b) for x, b in zip(a, w)]
            d = min(raw)
            b = tuple(x//d for x in raw)
            if max(b) > 3:
                continue
            J = sum(c*x*v for c,x,v in zip((1,-2,1),a,w))
            K = 1 + (w[0] == w[2])
            slack = K + F(2*d,3)*potential(b) - potential(a) - F(5,24)*sum(a)
            assert slack >= 0
            total += 1
            tight += slack == 0
            assert J < 3 + 2*d
            if -J >= 3 + 2*d:
                down.append((a,w,b,J,d))
    assert (total,tight,len(down)) == (38,13,2)
    print('transitions, tight, possible downward jumps:',total,tight,down)


def verify_constants():
    a,b = 114208327604,72057431991
    S,R,p,q = 3*a,3*b,10439860591,6586818670
    l2,u2 = log_bounds(2)
    l3,u3 = log_bounds(3)
    L,H = S*l2-R*u3,S*u2-R*l3
    lo,hi = p*l2-q*u3,p*u2-q*l3  # -ell
    assert 0 < lo < hi < H < F(1,10**10)
    assert a*q-b*p == -1 and 2*p < S
    # c=1-exp(ell), b_t=exp(ell)*(exp(A_t)-1).
    c0,c1 = lo/(1+lo),hi
    b0,b1 = 1-hi,1/(1-H)
    lower = S*c0*c0 - 2*c1*b1*p*H
    upper = S*c1*c1 - 2*c0*b0*p*L + b1*b1*p*H*H/2
    assert lower > F(478,1000)*4*H
    assert upper < F(1,2)*4*L
    # minimum of (5/8 - 13/8*(exp(Lambda)-1))*exp(-2*U)
    factor = (F(5,8) - F(13,8)*H/(1-H))*(1-2*H)
    assert factor > F(624999999,10**9)
    print('signed sum / (4 Lambda), lower and upper rounded:',float(lower/(4*H)),float(upper/(4*L)))
    print('absolute mass coefficient rounded:',float(factor))


def check_words():
    from verify_e2 import necklaces
    words = windows = transitions = 0
    for S in range(3, 13):
        for w in necklaces(S):
            D = 2**S-3**sum(w)
            if D <= 0:
                continue
            words += 1
            x = 0
            for i,v in enumerate(w):
                x = 3**v*x + (v << i)
            X = []
            for v in w:
                X.append(F(x,D))
                x = (3**v*x+v*D)//2
            for p in range(1,S):
                q = (2*p*sum(w)+S)//(2*S)
                windows += 1
                def state(t):
                    h = [sum(w[(t+k)%S] for k in range(i*p))-i*q for i in range(3)]
                    a = tuple(3**(max(h)-j) for j in h)
                    W = tuple(w[(t+i*p)%S] for i in range(3))
                    I = sum(c*v*X[(t+i*p)%S] for i,(c,v) in enumerate(zip((1,-2,1),a)))
                    return a,W,I,1/(a[0]*X[t%S])
                prev = state(0)
                for t in range(S):
                    a,W,I,y = prev
                    prev = state(t+1)
                    b,_,Ip,yp = prev
                    raw = [v*3**(1-u) for v,u in zip(a,W)]
                    d = min(raw)
                    J = sum(c*v*u for c,v,u in zip((1,-2,1),a,W))
                    assert tuple(v//d for v in raw)==b
                    assert 2*d*Ip==3*I+J
                    assert yp*(1+W[0]/(3*X[t]))==F(2*d,3)*y
                    transitions += 1
    print('primitive words, windows, transitions:',words,windows,transitions)


if __name__ == '__main__':
    verify_transitions()
    verify_constants()
    check_words()
