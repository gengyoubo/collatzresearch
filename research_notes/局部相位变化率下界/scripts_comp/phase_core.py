"""Phase energy V and local phase-rate profile for cycle words.

Generalised setting: map x -> (m x + d)/2 on odd steps, x/2 on even steps, word w (w_t=1 odd).
  D = 2^S - m^K, x_t = d c_t / D (exact rational periodic solution), 2 c_{t+1} = m^w c_t + w D.
  h_t = sum_{i<t} w_i - tK/S (shifted so min h = 0), H_t = m^{h_t}, mass_t = w_t/H_t,
  A = sum mass, M_t = sum_j j mass_{t+j}, Lambda = S log2 - K log m, z = Lambda/2,
  L_t = d H_t /(2 m sinh z) [ (1+z^2/4) A + Lambda (M_t/S - A/2) ]       (m=3,d=1: carry_energy.md)
  local class r_t mod 2m: r = w_t mod 2, 2^{j_t} r = d mod m (j_t = distance back to previous odd step)
  n_t = nearest point of r_t + 2m Z to L_t (ties -> smaller)
  e_t = (m^w n_t + d w - 2 n_{t+1})/(2m)   (integer),  HH = sum e_t^2
  p_t = (n_t - L_t)/H_t,  V = sum (p_{t+1}-p_t)^2,  b_t = (p_{t+1}-p_t) + m e_t / H_{t+1}
Backend: 'float' (fast, for enumeration) or 'mp' (mpmath, dps given).
"""
from fractions import Fraction as F
from math import gcd
import math

def lyndon(n):
    w = [-1]
    while w:
        w[-1] += 1; k = len(w)
        if k == n: yield w[:]
        while len(w) < n: w.append(w[len(w) - k])
        while w and w[-1] == 1: w.pop()

def numerators(w, m=3):
    S = len(w); K = sum(w); D = 2**S - m**K
    al, be = 1, 0
    for t, b in enumerate(w):
        if b: al, be = m*al, m*be + 2**t
    c = [be]
    for t in range(S - 1):
        v = m**w[t]*c[-1] + w[t]*D
        assert v % 2 == 0; c.append(v//2)
    v = m**w[S-1]*c[-1] + w[S-1]*D; assert v % 2 == 0 and v//2 == c[0]
    return c, D, K

def classes(w, m, d):
    S = len(w)
    j = next(i for i in range(1, S+1) if w[-i])
    rs = []
    for v in w:
        r = next(r for r in range(2*m) if r % 2 == v and (r*pow(2, j, m) - d) % m == 0)
        rs.append(r)
        j = 1 if v else j + 1
    return rs

def phase(w, m=3, d=1, backend='float', dps=50, profile=True):
    S = len(w); K = sum(w)
    c, D, _ = numerators(w, m)
    if backend == 'float':
        num = float; exp = math.exp; log = math.log; sinh = math.sinh
    else:
        import mpmath as mp
        mp.mp.dps = dps
        num = mp.mpf; exp = mp.exp; log = mp.log; sinh = mp.sinh
    L2 = log(num(2)); Lm = log(num(m))
    Lam = S*L2 - K*Lm
    z = Lam/2
    pre = [0]
    for v in w: pre.append(pre[-1] + v)
    hS = [S*pre[t] - K*t for t in range(S)]           # S*h_t (integers)
    hmin = min(hS)
    hS = [u - hmin for u in hS]
    W = F(max(hS), S)
    H = [exp(num(u)/S*Lm) for u in hS]
    mass = [num(v)/Hh for v, Hh in zip(w, H)]
    A = sum(mass)
    M = sum(i*mm for i, mm in enumerate(mass))
    scale = num(d)/(2*m*sinh(z))
    az = abs(z)
    E = abs(scale)*max(H)*A*(z*z/4 + exp(az)*az**3/6)
    rs = classes(w, m, d)
    Ls = []; ns = []; margins = []
    for t in range(S):
        Lt = scale*H[t]*((1 + z*z/4)*A + Lam*(M/S - A/2))
        Ls.append(Lt)
        r = rs[t]
        k = math.ceil(float((Lt - r)/(2*m)) - 0.5)
        # exact-ish nearest with backend arithmetic
        cand = [r + 2*m*(k+u) for u in (-1, 0, 1)]
        dist = [abs(Lt - x) for x in cand]
        best = min(range(3), key=lambda i: (dist[i], cand[i]))
        ns.append(cand[best])
        margins.append(abs(dist[best] - m))      # distance to a tie (tie at distance m)
        M = M + S*mass[t] - A
    e = []
    for t in range(S):
        u = m**w[t]*ns[t] + d*w[t] - 2*ns[(t+1) % S]
        assert u % (2*m) == 0
        e.append(u//(2*m))
    HH = sum(x*x for x in e)
    p = [(n - Lt)/Hh for n, Lt, Hh in zip(ns, Ls, H)]
    dp = [p[(t+1) % S] - p[t] for t in range(S)]
    V = sum(x*x for x in dp)
    b = [dp[t] + num(m)*e[t]/H[(t+1) % S] for t in range(S)]
    Ve = sum((num(m)*e[t]/H[(t+1) % S])**2 for t in range(S))
    # exact rational solution
    xs = [F(d*ct, D) for ct in c]
    G = gcd(D, d*c[0]); Q = abs(D)//G
    integer = (Q == 1)
    xf = [num(x.numerator)/x.denominator for x in xs]
    err = max(abs(Lt - x) for Lt, x in zip(Ls, xf))
    dev = max(abs(n - x) for n, x in zip(ns, xf))
    Delta = max(abs(Lt - n) for Lt, n in zip(Ls, ns))
    out = dict(w=''.join(map(str, w)), S=S, K=K, D=D, Q=Q, integer=integer, Lam=Lam, W=W,
               E=E, err=err, dev=dev, Delta=Delta, HH=HH, J=sum(1 for x in e if x), e=e,
               V=V, Ve=Ve, maxb=max(abs(x) for x in b), normb=sum(x*x for x in b),
               b=b, dp=dp, p=p, H=H, L=Ls, n=ns, r=rs, margin=min(margins), xs=xs)
    if profile:
        pf = [float(x) for x in p]
        best = 0.0
        for i in range(S):
            for l in range(1, S):
                v = abs(pf[(i+l) % S] - pf[i])/l
                if v > best: best = v
        out['Rmax'] = best
        delta = float(out['maxb'])
        # greedy disjoint blocks (linear order starting at 0, cycle closed at S) exceeding delta*(len)
        cnt = 0; cut = 0
        for j in range(1, S+1):
            pj = pf[j % S]
            if any(abs(pj - pf[i]) > delta*(j - i)*(1 + 1e-12) + 1e-15 for i in range(cut, j)):
                cnt += 1; cut = j
        out['Nexc'] = cnt
    return out
