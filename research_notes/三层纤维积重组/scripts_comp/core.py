# core.py -- exact layer invariants for Collatz-type cycles (fiber-product a/b/c layers)
# Convention: word w (list of 0/1), w_t = 1 means odd step  x -> (m x + 1)/2, else x -> x/2.
# Normalised (T_1) rational cycle: x_t = c_t / D, D = 2^S - m^K, 2 c_{t+1} = m^{w_t} c_t + w_t D, c_t > 0.
# A realisation of w as an integer cycle of T_d: n -> (m n + d)/2 has n_t = d c_t / D.
from fractions import Fraction as F
from math import gcd, log

def lyndon(n):
    w = [-1]
    while w:
        w[-1] += 1; k = len(w)
        if k == n: yield w[:]
        while len(w) < n: w.append(w[len(w) - k])
        while w and w[-1] == 1: w.pop()

def numerators(w, m=3):
    S = len(w); K = sum(w); D = 2**S - m**K
    al, be = 1, 0                      # x_t = (al*x0 + be)/2^t
    for t, b in enumerate(w):
        if b: al, be = m*al, m*be + 2**t
    assert al == m**K
    c = [be]                           # c_0 = B
    for t in range(S - 1):
        v = m**w[t]*c[-1] + w[t]*D
        assert v % 2 == 0; c.append(v//2)
    v = m**w[S-1]*c[-1] + w[S-1]*D; assert v//2 == c[0] and v % 2 == 0
    return c, D, K

def partners(a, b):
    out = []
    for p in range(1, a+1):
        for s in (1, -1):
            if (s + b*p) % a == 0:
                qp = (s + b*p)//a
                if qp >= 0 and (p, qp) not in out: out.append((p, qp))
    return out

def v_p(n, p):
    n = abs(n); k = 0
    if n == 0: return 10**9
    while n % p == 0: n //= p; k += 1
    return k

def part_dividing(n, M):
    """largest divisor of n composed of primes dividing M (no factoring)."""
    n = abs(n); r = 1
    g = gcd(n, M)
    while g > 1:
        while n % g == 0: n //= g; r *= g
        g = gcd(n, M)
    return r

def window_stats(w, xs, m, p, qp):
    S = len(w); pre = [0]
    for c in w*((2*p)//S + 3): pre.append(pre[-1] + c)
    X = lambda t: xs[t % S]
    zs = []; Is = []; tl = True; alt = True
    for t in range(S):
        n1 = pre[t+p] - pre[t]; n2 = pre[t+2*p] - pre[t]
        e = (0, n1 - qp, n2 - 2*qp)
        z = X(t) - 2*F(m)**(qp - n1)*X(t+p) + F(m)**(2*qp - n2)*X(t+2*p)
        E = max(e)
        if max(e) - min(e) > 1: tl = False
        if F(m)**(qp - n1)*X(t+p)/X(t) >= 1: alt = False
        zs.append(z); Is.append(z*F(m)**E)
    sg = [0 if z == 0 else (1 if z > 0 else -1) for z in zs]
    nz = [s for s in sg if s != 0]
    chg = sum(1 for i in range(len(nz)) if nz[i] != nz[i-1]) if nz else 0
    Dp = 2**p - m**qp
    mu = F(Dp*Dp, 4**p)
    T = sum(F(1)/x for x in xs)
    xmin = min(abs(x) for x in xs)
    nonzeroI = [abs(I) for I in Is if I != 0]
    return dict(p=p, q=qp, Dp=Dp, tl=tl, alt=alt, zeros=sum(1 for s in sg if s == 0),
                signchg=chg, signs=''.join('0' if s == 0 else ('+' if s > 0 else '-') for s in sg),
                muS_T=float(mu*S/abs(T)), mu_xmin=float(mu*xmin),
                minI=(min(nonzeroI) if nonzeroI else None), smallI=any(0 < a < 1 for a in nonzeroI),
                gcdDDp=None)

def balance_width(w):
    S = len(w); K = sum(w); h = []; n = 0
    for t in range(S):
        h.append(F(n) - F(K*t, S)); n += w[t]
    return max(h) - min(h)

def order_reversals(w, xs, m):
    """proportional-shift reversals (only for g=gcd(S,K)>=2): y_t = m^{-h_t} x_t, f_t = sgn(y_{t+a}-y_t)."""
    S = len(w); K = sum(w); g = gcd(S, K)
    if g < 2: return None
    a = S//g; b = K//g
    # y_{t+a}/y_t = m^{-(N(t,t+a) - b)} x_{t+a}/x_t  (the beta*a term is b)
    pre = [0]
    for c in w*2: pre.append(pre[-1] + c)
    f = []
    for t in range(S):
        r = F(m)**(b - (pre[t+a] - pre[t]))*xs[(t+a) % S] - xs[t]
        f.append(0 if r == 0 else (1 if r > 0 else -1))
    nz = [s for s in f if s != 0]
    return sum(1 for i in range(len(nz)) if nz[i] != nz[i-1])

def carries(c, D, w, m, N):
    """c_t = k_t N + rho_t (0<=rho<N), N | D. returns (k, rho, kappa). recursion 2k'=m^w k + w D/N + kappa"""
    S = len(c); k = [ct // N for ct in c]; rho = [ct % N for ct in c]
    kap = []
    for t in range(S):
        u = m**w[t]*rho[t] - 2*rho[(t+1) % S]
        assert u % N == 0; kp = u//N
        assert 2*k[(t+1) % S] == m**w[t]*k[t] + w[t]*(D//N) + kp
        kap.append(kp)
    return k, rho, kap

def product_formula(c, D):
    """per t: log|x|_inf + sum_v log|x|_v = 0 for x=c/D, split into inf, 2, 3, D-primes, rest (exact parts)."""
    rows = []
    aD = abs(D)
    for ct in c:
        x = F(ct, D); num = abs(x.numerator); den = x.denominator
        Linf = log(num) - log(den)
        L2 = -v_p(num, 2)*log(2) + v_p(den, 2)*log(2)
        L3 = -v_p(num, 3)*log(3) + v_p(den, 3)*log(3)
        num23 = num // (2**v_p(num, 2)*3**v_p(num, 3))
        den3 = den // 3**v_p(den, 3)
        nD = part_dividing(num23, aD)
        LD = log(den3) - log(nD)                             # den | D always
        nrest = num23 // nD
        Lrest = -log(nrest)
        rows.append((Linf, L2, L3, LD, Lrest))
    return rows

def two_adic_tail(x, maxb=10**6):
    """eventual 2-adic period and tail type of rational x with odd denominator."""
    n, b = x.numerator, x.denominator
    if b > maxb: return (None, None)
    seen = {}; k = 0; digs = []
    while n not in seen:
        seen[n] = k; d = n & 1; digs.append(d); n = (n - d*b)//2; k += 1
    per = k - seen[n]; tail = digs[seen[n]:]
    return per, ('0^inf' if tail == [0] else '1^inf' if tail == [1] else 'mixed')

def analyse(w, m=3, realise=None):
    """realise: additive constant d of the integer realisation (n_t = d c_t / D), or None (rational only)."""
    c, D, K = numerators(w, m); S = len(w)
    xs = [F(ct, D) for ct in c]
    G = gcd(c[0], abs(D)); b = abs(D)//G
    g = gcd(S, K); A, B = S//g, K//g
    r = dict(m=m, S=S, K=K, g=g, D=D, w=''.join(map(str, w)), bw=b, G=G)
    # ---- a-layer
    r['a_m3'] = (m == 3)
    r['a_trivword'] = (r['w'] in ('01', '10'))
    r['a_x3unit'] = all(F(x).numerator % 3 != 0 for x in xs) if m == 3 else None
    if realise is not None:
        ns = [realise*ct // D for ct in c]
        assert all(realise*ct % D == 0 for ct in c)
        r['n'] = ns if S <= 40 else ns[:40]
        r['nmin'] = min(ns, key=abs)
        r['a_mod8'] = sorted(set(n % 8 for n in ns)); r['a_mod9'] = sorted(set(n % 9 for n in ns))
        r['d'] = realise
        # parity matches word in realisation units
        assert all((n & 1) == wt for n, wt in zip(ns, w))
    r['a_xmod9'] = sorted(set((x.numerator*pow(x.denominator, -1, 9)) % 9 for x in xs)) if m == 3 else None
    r['a_2tail'] = two_adic_tail(xs[0])
    # ---- b-layer
    r['b_signD'] = 1 if D > 0 else -1
    r['b_signx'] = 1 if xs[0] > 0 else -1
    r['b_xmin'] = float(min(abs(x) for x in xs))
    r['b_Wbal'] = float(balance_width(w))
    r['b_Mrev'] = order_reversals(w, xs, m)
    wins = []
    if K > 0:
        for (p, qp) in partners(A, B):
            if p*K == qp*S: continue
            ws = window_stats(w, xs, m, p, qp); ws['gcdDDp'] = gcd(D, ws['Dp']); wins.append(ws)
    r['wins'] = wins
    # ---- c-layer
    r['c_int'] = (b == 1)
    r['c_cmodD'] = c[0] % abs(D)
    r['c_Phi1'] = None
    if g >= 2:
        P = 2**A - m**B
        r['c_Phi1'] = P; r['c_bw_div_P'] = (P != 0 and P % b == 0)
    # ---- glue: carries for N=|D| (target q=1) and for N=|D|/q (own q) when realised
    k, rho, kap = carries(c, D, w, m, abs(D))
    r['g_kap_nonzero'] = sum(1 for v in kap if v != 0); r['g_kap_set'] = sorted(set(kap))
    r['g_k'] = k[:12]
    if realise is not None and abs(D) % abs(realise) == 0 and False: pass
    if realise is not None:
        N = abs(D)//gcd(abs(D), abs(realise))   # N | c_t  iff realisation integral
        k2, rho2, kap2 = carries(c, D, w, m, N) if abs(D) % N == 0 else (None, None, None)
        r['g_kapq_nonzero'] = sum(1 for v in kap2 if v != 0)
    pf = product_formula(c, D)
    r['pf_mean'] = [sum(col)/S for col in zip(*pf)]
    r['pf_maxsum'] = max(abs(sum(row)) for row in pf)
    r['pf_slack'] = log(float(min(abs(x) for x in xs))) + log(b) if True else None
    return r
