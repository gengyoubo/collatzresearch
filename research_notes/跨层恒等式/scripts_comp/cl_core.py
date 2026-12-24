"""Cross-layer data for a cycle word (map x -> (m^w x + d w)/2).
Exact layer: C_t (d=1 rotation numerators), X_t = d*C_t (numerator of x_t over D), D = 2^S - m^K,
  G = gcd(|D|, X_t) (t-independent), Q = |D|/G, rho_t = X_t mod |D|, kf_t = floor(x_t),
  kappa_t = (a_t rho_t - 2 rho_{t+1})/|D|   (sign-adjusted for D<0: we use x_t = X_t/D directly)
Rounding layer (phase_core): n_t = r_t + 2m*km_t nearest point to predictor L_t, g_t from
  m^w r_t + d w - 2 r_{t+1} = 2m g_t, e_t = (a_t n_t + d w_t - 2 n_{t+1})/(2m), U_t = Q (n_t - x_t)/(2m).
Dedekind sums exact (reciprocity)."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from math import gcd
from phase_core import phase, lyndon, numerators, classes

def dedekind(h, k):
    """s(h,k), k>0, any integer h (reduces by gcd)."""
    assert k > 0
    g = gcd(h, k)
    h //= g; k //= g
    h %= k
    s = F(0); sign = 1
    while k > 1 and h != 0:
        # s(h,k) = -s(k,h) + (h/k + k/h + 1/(hk))/12 - 1/4
        s += sign*(F(h, k) + F(k, h) + F(1, h*k))/12 - sign*F(1, 4)
        sign = -sign
        h, k = k % h, h
    return s

def saw(q):
    """((q)) for Fraction q."""
    if q.denominator == 1: return F(0)
    return q - (q.numerator // q.denominator) - F(1, 2)

def s2(n):
    return bin(abs(n)).count('1')

def s3(n):
    n = abs(n); s = 0
    while n: s += n % 3; n //= 3
    return s

def vp(n, p):
    if n == 0: return 10**9
    v = 0
    while n % p == 0: n //= p; v += 1
    return v

def factor(n):
    n = abs(n); f = {}; p = 2
    while p*p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1 if p == 2 else 2
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def data(w, m=3, d=1, rounding=True):
    S = len(w); K = sum(w)
    C, D, _ = numerators(w, m)
    aD = abs(D)
    X = [d*c for c in C]
    G = gcd(aD, X[0]); Q = aD//G
    assert all(gcd(aD, x) == G for x in X)
    x = [F(v, D) for v in X]
    rho = [v % aD for v in X]                 # residues of numerator mod |D|
    fr = [xx - (xx.numerator//xx.denominator) for xx in x]   # frac(x_t)
    kf = [xx.numerator//xx.denominator for xx in x]
    a = [m**b for b in w]
    # kappa in the x-normalisation: 2 kf_{t+1} = a kf_t + d w + kappa  (kappa from fractional parts)
    kap = [2*kf[(t+1) % S] - a[t]*kf[t] - d*w[t] for t in range(S)]
    # check: kappa_t = a_t frac_t - 2 frac_{t+1}
    assert all(kap[t] == a[t]*fr[t] - 2*fr[(t+1) % S] for t in range(S))
    N = [0]
    for b in w: N.append(N[-1] + b)
    o = dict(w=''.join(map(str, w)), S=S, K=K, m=m, d=d, D=D, G=G, Q=Q, C=C, X=X, x=x, rho=rho,
             fr=fr, kf=kf, kap=kap, a=a, N=N)
    if rounding:
        ph = phase(w, m, d, profile=False)
        if ph['margin'] < 1e-8 or ph['HH'] == 0:
            ph = phase(w, m, d, backend='mp', dps=60, profile=False)
        n = [int(v) for v in ph['n']]
        r = ph['r']
        e = ph['e']
        mm = 2*m
        km = [(n[t] - r[t])//mm for t in range(S)]
        g = [(a[t]*r[t] + d*w[t] - 2*r[(t+1) % S])//mm for t in range(S)]
        U = [Q*(n[t] - x[t])/mm for t in range(S)]
        assert all(u.denominator == 1 for u in U)
        U = [int(u) for u in U]
        L = [float(v) for v in ph['L']]
        psi = [(n[t] - L[t])/mm for t in range(S)]        # = psi(theta_t)
        p = [float(v) for v in ph['p']]
        H = [float(v) for v in ph['H']]
        o.update(n=n, r=r, e=e, km=km, g=g, U=U, L=L, psi=psi, p=p, H=H, HH=ph['HH'],
                 Lam=float(ph['Lam']), margin=float(ph['margin']), E=float(ph['E']))
    return o

def all_words(Smax, m=3, sign=+1, Smin=1):
    for S in range(Smin, Smax+1):
        for w in lyndon(S):
            K = sum(w)
            if K == 0: continue
            D = 2**S - m**K
            if D == 0 or (D > 0) != (sign > 0): continue
            yield w

def find_cycles(m, d, xmax, maxsteps=2000):
    """Cycles of x -> x/2 (even), (m x + d)/2 (odd), started from 1..xmax (positive & negative).
    Returns list of (word as Lyndon rotation, min element)."""
    seen = {}
    out = []
    for s0 in list(range(1, xmax+1)) + list(range(-xmax, 0)):
        xx = s0; traj = []; pos = {}
        for _ in range(maxsteps):
            if xx in pos: break
            if abs(xx) > 10**15: xx = None; break
            pos[xx] = len(traj); traj.append(xx)
            xx = xx//2 if xx % 2 == 0 else (m*xx + d)//2
        if xx is None or xx not in pos: continue
        cyc = traj[pos[xx]:]
        key = min(cyc)
        if key in seen: continue
        if xx == 0: continue
        seen[key] = 1
        w = [v % 2 for v in cyc]
        S = len(w)
        rots = [w[i:] + w[:i] for i in range(S)]
        lw = min(rots)
        # primitive?
        out.append((lw, key, len(cyc)))
    return out
