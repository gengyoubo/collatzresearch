"""Large-S samples of M_flip (exact rational cycles).
Families:
  R  : uniform random words with S=3a, R=3b ones (primitive)
  CB : near-Christoffel: cube of Christoffel(a,b) with one adjacent 10->01 swap
  SIN: sinusoidal height: w_t = floor(beta(t+1)+H(t+1)+th) - floor(beta t + H(t)+th),
       H(t) = A sin(2 pi k t / S)
Also checks the identity f_t = sgn(U_a(t) - Lambda/3) with
U_a(t)=sum_{j in [t,t+a)} w_j log(1+1/(3x_j)) for D>0.
"""
import sys, os, random, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mflip import analyze
from fractions import Fraction as F
random.seed(7)

def bfor(a, beta=0.6):
    # coprime b near beta*a
    best = None
    for b in range(1, a):
        if math.gcd(a, b) == 1 and (best is None or abs(b/a-beta) < abs(best/a-beta)):
            best = b
    return best

def primitive(w):
    s = ''.join(map(str, w)); S = len(s)
    return not any(s == s[k:]+s[:k] for k in range(1, S) if S % k == 0)

def christoffel(a, b):
    return [((t+1)*b)//a - (t*b)//a for t in range(a)]

def check_identity(w):
    r = analyze(w)
    if r['D'] < 0: return None
    a = r['a']; S = 3*a; c, D = r['c'], r['D']
    u = [math.log1p(D/(3*c[j])) if w[j] else 0.0 for j in range(S)]  # 1/(3x)=D/(3c)
    Lam = sum(u)
    ok = True
    for t in range(S):
        U = sum(u[(t+i) % S] for i in range(a))
        s = (U > Lam/3) - (U < Lam/3)
        if abs(U-Lam/3) > 1e-9*Lam and s != r['f'][t]: ok = False
    return ok

out = []
# identity check on a few words
idc = collections.Counter()
for _ in range(200):
    a = random.randint(4, 30); b = bfor(a, random.uniform(0.5, 0.62))
    w = [1]*(3*b) + [0]*(3*a-3*b); random.shuffle(w)
    if not primitive(w): continue
    idc[check_identity(w)] += 1
print('identity f_t = sgn(U_a - Lambda/3) on D>0 random words:', dict(idc))

# R family
print('\n[R] uniform random words, beta~0.6')
for a in [10, 20, 50, 100, 200, 400]:
    b = bfor(a); hist = collections.Counter(); Ws = []
    n = 300 if a <= 100 else 80
    for _ in range(n):
        w = [1]*(3*b) + [0]*(3*a-3*b); random.shuffle(w)
        if not primitive(w): continue
        r = analyze(w); hist[r['M']] += 1; Ws.append(r['aW']/a)
    print('  a=%d b=%d n=%d meanW=%.2f M-hist=%s mean M=%.2f' % (a, b, sum(hist.values()), sum(Ws)/len(Ws), dict(sorted(hist.items())), sum(k*v for k, v in hist.items())/sum(hist.values())))

# CB family: all positions of the bump
print('\n[CB] cube of Christoffel(a,b) + one adjacent swap (all swap positions)')
for a in [7, 10, 20, 31, 50, 101, 200]:
    for beta in [0.55, 0.6]:
        b = bfor(a, beta); C = christoffel(a, b)*3; hist = collections.Counter(); Wv = set()
        S = 3*a
        for i in range(S):
            j = (i+1) % S
            if C[i] == C[j]: continue
            w = C[:]; w[i], w[j] = w[j], w[i]
            if not primitive(w): continue
            r = analyze(w); hist[r['M']] += 1; Wv.add(r['aW'])
        print('  a=%d b=%d  W in %s  M-hist=%s' % (a, b, sorted(F(x, a) for x in Wv), dict(sorted(hist.items()))))

# SIN family
print('\n[SIN] sinusoidal heights H=A sin(2 pi k t/S): M (theta averaged over 5 phases)')
for a in [50, 100, 200]:
    b = bfor(a); S = 3*a; beta = b/a
    for k in [1, 2, 3, 4, 5, 7, 8]:
        row = []
        for A in [0.3, 1.0, 3.0, 10.0]:
            Ms = []
            for th in [0.1, 0.3, 0.5, 0.7, 0.9]:
                Hf = lambda t: beta*t + A*math.sin(2*math.pi*k*t/S) + th
                w = [math.floor(Hf(t+1)) - math.floor(Hf(t)) for t in range(S)]
                if min(w) < 0 or max(w) > 1:
                    continue
                assert sum(w) == 3*b
                if not primitive(w): Ms.append('np'); continue
                r = analyze(w); Ms.append(r['M'])
            row.append('A=%g:%s' % (A, Ms))
        print('  a=%d k=%d  ' % (a, k) + '  '.join(row))
