from fractions import Fraction as F
from itertools import product, combinations
import random, math

def odd_cycles(a, c, starts, maxit=10000, bound=10**15):
    found = {}
    for x0 in starts:
        x = x0; seen = {}
        for it in range(maxit):
            if x in seen:
                # extract cycle
                cyc = []; y = x
                while True:
                    cyc.append(y)
                    y = y//2 if y % 2 == 0 else a*y + c
                    if y == x: break
                odd = tuple(sorted(v for v in cyc if v % 2))
                if odd: found[odd] = True
                break
            seen[x] = 1
            x = x//2 if x % 2 == 0 else a*x + c
            if abs(x) > bound: break
    return list(found)

def ordered_odd(a, c, X):
    # return odd elements in orbit order with gaps u
    x = min(X); seq = []; us = []
    y = x
    while True:
        seq.append(y); z = a*y + c; u = 0
        while z % 2 == 0: z //= 2; u += 1
        us.append(u); y = z
        if y == x: break
    return seq, us

def stats(X):
    X = list(X); K = len(X)
    S2 = set(a+b for a in X for b in X)
    D2 = set(a-b for a in X for b in X)
    r = {}
    for a in X:
        for b in X: r[a+b] = r.get(a+b, 0)+1
    E = sum(v*v for v in r.values())
    triv = 2*K*K - K
    return dict(K=K, sig=len(S2)/K, sidon=len(S2)/(K*(K+1)/2), diffs=len(D2), E=E, Etriv=triv)

def cross_energy(A, B):
    r = {}
    for a in A:
        for b in B: r[a-b] = r.get(a-b, 0)+1
    return sum(v*v for v in r.values()), max(r.values())

def dyadic_energy(X, a, c, Umax=None):
    # E(aX+c, 2^{u}X over u in U) : the "relation" set
    seq, us = ordered_odd(a, c, X)
    A = [a*x + c for x in X]
    U = sorted(set(us))
    B = [2**u * x for u in U for x in X]
    return cross_energy(A, B), len(A), len(B)

def show(name, a, c, X):
    s = stats(X)
    (E, rmax), nA, nB = dyadic_energy(X, a, c)
    seq, us = ordered_odd(a, c, X)
    print(f"{name:28s} K={s['K']:3d} sigma=|X+X|/|X|={s['sig']:.3f} sidon={s['sidon']:.3f} E={s['E']} (triv {s['Etriv']}) "
          f"E(aX+c,2^UX)={E} |A||B|={nA*nB} rmax={rmax} ratio E/(|A|^1.5|B|^1.5)={E/((nA*nB)**1.5):.4f} u={us}")

print("=== real cycles ===")
tests = []
for (a, c) in [(3, 1), (3, -1), (5, 1), (181, 1), (3, 5), (3, 13), (3, 7), (3, 11), (3, 17), (3, 23), (3, 29), (3, 31) , (3, 37), (3, 41), (3, 43), (3, 47), (3, 49)]:
    cyc = odd_cycles(a, c, range(-200, 4000) if c == 1 and a == 3 else range(1, 4000))
    for X in cyc:
        if a == 3 and c == 1 and X == (1,): continue
        tests.append((f"{a}x+{c} min={min(X)}", a, c, X))
for m in range(3, 9):
    a = 2**m - 3
    X = odd_cycles(a, 9, [1])[0]
    tests.append((f"F3 m={m} ({a}x+9)", a, 9, X))
for t in tests:
    if len(t[3]) >= 2: show(*t)

print("\n=== hypothetical 3x+1 rational cycles: sigma/E equal to integer cycle of 3x+Q1 (scaling) ===")
def Cw(w, a=3):
    K = len(w); s = 0; C = 0
    for i in range(K):
        C += a**(K-1-i) * 2**s; s += w[i]
    return C
def rat_cycle(w, a=3):
    K = len(w); S = sum(w); D = 2**S - a**K
    xs = [F(Cw(w[j:]+w[:j], a), D) for j in range(K)]
    return xs, D
random.seed(1)
for w in [(1, 4), (1, 1, 1, 1, 4), (1, 1, 1, 2, 1, 1, 4), (1, 2, 1, 2, 1, 2, 1, 1, 4), (2,)*0 + (1, 1, 2, 1, 2, 2, 1, 3)]:
    xs, D = rat_cycle(w)
    g = 0
    for x in xs: g = math.gcd(g, x.denominator)
    Q1 = max(x.denominator for x in xs)
    Xd = [int(x*Q1) for x in xs]
    s1 = stats(xs); s2 = stats(Xd)
    print(w, "D=", D, "Q1=", Q1, "rational sigma", round(s1['sig'], 3), "E", s1['E'], "| integer 3x+Q1 sigma", round(s2['sig'], 3), "E", s2['E'],
          "| check cycle:", all((3*Xd[j]+Q1) == 2**w[j]*Xd[(j+1) % len(w)] for j in range(len(w))))

print("\n=== long random words near log2(3) (hypothetical cycles), K up to 306 ===")
for K, S in [(17, 27), (41, 65), (53, 84), (100, 159), (306, 485)]:
    vals = []
    for trial in range(3):
        # random composition of S into K positive parts
        cuts = sorted(random.sample(range(1, S), K-1))
        w = tuple(b-a for a, b in zip([0]+cuts, cuts+[S]))
        xs, D = rat_cycle(w)
        Q1 = 1
        for x in xs: Q1 = Q1*x.denominator//math.gcd(Q1, x.denominator)
        Xd = [int(x*Q1) for x in xs]
        s = stats(Xd)
        vals.append((round(s['sidon'], 4), s['E'], s['Etriv'], len(set(Xd)) == K))
    print(f"K={K} S={S}: (sidon fraction, E, trivial E, distinct)", vals)

print("\n=== Sidon / size: x_max needed for K-element Sidon-like set (Erdos-Turan |A|<=sqrt(N)+N^{1/4}+1) ===")
for K in [17, 91, 1000, 10**6]:
    print(K, "x_max >~", (K-1)**2 // 1, "  vs known x_min>=2^71 ~ 2.4e21")
