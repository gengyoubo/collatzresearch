"""Core objects for the multi-scale second-difference study.
Conventions (signed_lower.md sec.2, log_e2.md sec.1):
  word w (length S, R ones), cycle x_t = C_t/D, D = 2^S-3^R, x_{t+1}=(3^{w_t}x_t+w_t)/2.
  N_t(k) = #ones in w[t..t+k-1] (cyclic).  Window (p,q'): H_i=N_t(ip)-iq', A_i=3^{maxH-H_i},
  I_t = sum_i l_i A_i x_{t+ip} (l=(1,-2,1)),  z_t = I_t/A_0,  g_t = z_t/x_t.
  r_t = 3^{q'-N_t(p)},  a_t = r_t x_{t+p}/x_t = e^{ell+A_t},  Delta^2_p U(t) = log(a_{t+p}/a_t).
For a general orbit segment (real trajectory) pass C = list of integers and D = 1 (non-cyclic)."""
import math
from math import gcd
from fractions import Fraction as Fr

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

def cycle_C(w):
    S = len(w); R = sum(w); D = 2**S - 3**R
    c = 0
    for i, b in enumerate(w): c = 3**b*c + (b << i)
    C = []
    for b in w:
        C.append(c); c = (3**b*c + b*D)//2
    assert c == C[0]
    if D < 0:  # make C/D the actual cycle point with sign handled by D
        pass
    return C, D

def reduced_Q(C, D):
    return abs(D)//gcd(abs(D), C[0])

def free6(n):
    n = abs(n)
    while n and n % 2 == 0: n //= 2
    while n and n % 3 == 0: n //= 3
    return n

class Cyc:
    """cyclic word with exact data"""
    def __init__(self, w):
        self.w = list(w); self.S = len(w); self.R = sum(w)
        self.C, self.D = cycle_C(self.w)
        self.Q = reduced_Q(self.C, self.D)
        self.sgn = 1 if self.D > 0 else -1
        S = self.S
        self.pref = [0]
        for b in self.w*8: self.pref.append(self.pref[-1]+b)
        self.logC = [math.log(abs(c)) for c in self.C]
    def N(self, t, k):
        """ones in w[t..t+k-1] cyclic, k may exceed S"""
        S = self.S; R = self.R
        t %= S
        full, rem = divmod(k, S)
        return full*R + self.pref[t+rem] - self.pref[t]
    def c(self, t): return self.C[t % self.S]
    def x(self, t): return Fr(self.C[t % self.S], self.D)
    # ---------- scale-p objects ----------
    def DI(self, t, p, q):
        """returns (D*I_t, A-tuple, H-tuple); exact ints"""
        H = [self.N(t, i*p) - i*q for i in range(3)]
        m = max(H); A = [3**(m-h) for h in H]
        val = A[0]*self.c(t) - 2*A[1]*self.c(t+p) + A[2]*self.c(t+2*p)
        return val, A, H
    def signI(self, t, p, q):
        v, _, _ = self.DI(t, p, q); v *= self.sgn
        return (v > 0) - (v < 0)
    def d2U(self, t, p):
        """Delta^2_p U(t) = log(3^{N_t(p)-N_{t+p}(p)} C_{t+2p} C_t / C_{t+p}^2), float; exact sign separately"""
        e = self.N(t, p) - self.N(t+p, p)
        return (e*math.log(3) + self.logC[(t+2*p) % self.S] + self.logC[t % self.S]
                - 2*self.logC[(t+p) % self.S])
    def sign_d2U(self, t, p):
        e = self.N(t, p) - self.N(t+p, p)
        num = self.c(t+2*p)*self.c(t); den = self.c(t+p)**2   # same sign (C all same sign)
        if e >= 0: num *= 3**e
        else: den *= 3**(-e)
        num, den = abs(num), abs(den)
        return (num > den) - (num < den)
    def g(self, t, p, q):
        v, A, _ = self.DI(t, p, q)
        return v/(A[0]*self.c(t))   # = z_t/x_t (D cancels)

def sine_word(S, R, amp, phase=0.37, shift=0.123):
    beta = R/S
    N = [math.floor(beta*t+amp*math.sin(2*math.pi*t/S+phase)+shift) for t in range(S+1)]
    N = [n-N[0] for n in N]
    assert N[S] == R
    w = [N[t+1]-N[t] for t in range(S)]
    assert all(b in (0, 1) for b in w)
    return w

def word_of_orbit(x0, k=1, maxlen=10**6):
    """parity word of a 3x+k cycle through x0 (shortcut map), or None"""
    xs = [x0]; w = []
    x = x0
    for _ in range(maxlen):
        b = x & 1; w.append(b)
        x = (3*x+k)//2 if b else x//2
        if x == x0: return w, xs
        xs.append(x)
    return None

def runs_cyclic(neg):
    S = len(neg)
    if all(neg): return [S]
    if not any(neg): return []
    s0 = next(i for i in range(S) if not neg[i])
    out = []; cur = 0
    for i in range(1, S+1):
        if neg[(s0+i) % S]: cur += 1
        else:
            if cur: out.append(cur)
            cur = 0
    return out
