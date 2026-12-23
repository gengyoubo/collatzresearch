"""Shared exact routines. Shortcut map T(x)=(3x+1)/2 (odd), x/2 (even), on Z_(2) rationals.
z^{(p,r)}_t = x_t - 2*3^{r-n1} x_{t+p} + 3^{2r-n12} x_{t+2p},  n1=N_t(p), n12=N_t(2p).
I_t = 3^{maxH} z_t (signed_lower sec.2, H_i=N_t(ip)-i r).  2^{2p} z_t = B_p x_t + C_p,
B_p=(2^p-3^r)^2,  C_p = 3^{2r-n12} c(2p) - 2^{p+1} 3^{r-n1} c(p)  in Z[1/3],
where 2^k x_{t+k} = 3^{N(k)} x_t + c(k),  c(k+1)=3^{w_k} c(k) + w_k 2^k."""
from fractions import Fraction as F
from math import isqrt, gcd

def orbit_num(a, b, L):
    """numerators of T^k(a/b), k<L, b odd fixed."""
    out = [a]
    for _ in range(L-1):
        a = (3*a+b)//2 if a & 1 else a//2
        out.append(a)
    return out

def word_consts(w):
    c = [0]; N = [0]
    for k, v in enumerate(w):
        c.append(3**v*c[-1] + v*2**k); N.append(N[-1]+v)
    return c, N

def BC(w, p, r):
    c, N = word_consts(w[:2*p])
    B = (2**p - 3**r)**2
    C = F(3)**(2*r-N[2*p])*c[2*p] - 2**(p+1)*F(3)**(r-N[p])*c[p]
    return B, C

def zval(xs, t, p, r, par):
    """xs: list of Fractions (or ints); par: parity list."""
    n1 = sum(par[t:t+p]); n12 = sum(par[t:t+2*p])
    return xs[t] - 2*F(3)**(r-n1)*xs[t+p] + F(3)**(2*r-n12)*xs[t+2*p]

def zero_rs(a0, aq, a2q, n2, n12):
    """all r>=0 with a2q*u^2 - 2*3^n2*aq*u + 3^n12*a0 = 0, u=3^r (numerators, common odd denom)."""
    res = []
    if a2q == 0:
        # linear: 2*3^n2*aq*u = 3^n12*a0
        if aq == 0:
            return [] if a0 != 0 else ['all']
        num, den = 3**n12*a0, 2*3**n2*aq
        if num % den: return []
        u = num//den
        cand = [u]
    else:
        bb = 3**n2*aq
        disc = bb*bb - a2q*3**n12*a0
        if disc < 0: return []
        s = isqrt(disc)
        if s*s != disc: return []
        cand = []
        for num in (bb+s, bb-s):
            if num % a2q == 0: cand.append(num//a2q)
    for u in set(cand):
        if u >= 1:
            r = 0
            while u % 3 == 0: u //= 3; r += 1
            if u == 1: res.append(r)
    return sorted(set(res))

def v(n, l):
    n = abs(n)
    if n == 0: return None
    k = 0
    while n % l == 0: n //= l; k += 1
    return k

def minperiod(w):
    n = len(w)
    for d in range(1, n+1):
        if all(w[i] == w[i-d] for i in range(d, n)): return d
    return n

def necklaces(n):
    a = [0]*(n+1)
    def gen(i, p):
        if i > n:
            if p == n: yield tuple(a[1:])
            return
        a[i] = a[i-p]; yield from gen(i+1, p)
        if a[i-p] == 0:
            a[i] = 1; yield from gen(i+1, i)
    yield from gen(1, 1)

def cycle_x(w):
    """rational cycle points x_t = a_t/D for cyclic word w."""
    S = len(w); R = sum(w); D = 2**S - 3**R
    c, N = word_consts(w)
    # 2^S x = 3^R x + c(S) -> x0 = c(S)/D
    x0 = F(c[S], D)
    xs = [x0]
    for t in range(S-1):
        x = xs[-1]; xs.append((3*x+1)/2 if w[t] else x/2)
    return xs, D
