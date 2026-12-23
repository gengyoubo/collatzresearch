"""Order-reversal analogue on real 3x+1 trajectories (T(x)=(3x+1)/2, x/2).
For a cycle with D>0 one has exactly f_t = sgn(U_a(t) - Lambda/3), where
u_j = w_j log(1+1/(3x_j)), U_a(t)=sum_{[t,t+a)} u, Lambda = sum over cycle.
(Checked in sample_large.py.)  For an orbit window [s,s+3a) we use
  cyclic   : u restricted to the window, extended 3a-periodically; count the
             cyclic sign changes of U_a(t)-Lambda_win/3, t in window  (= M of the
             'closed-up' window; every column has both signs)
  linear   : t in [s, s+2a], U_a uses true orbit values, threshold = Lambda_win/3,
             count sign changes along t (no wrap).
Equivalently the window is closed by the real beta_win making y_{s+3a}=y_s.
Windows: consecutive disjoint windows starting at s=0 until the orbit hits 1.
"""
import random, math, collections
random.seed(11)

def orbit(n):
    xs = [n]
    while n != 1:
        n = (3*n+1)//2 if n & 1 else n//2
        xs.append(n)
    return xs

def changes(v, cyc):
    s = [1 if x > 0 else -1 for x in v if x != 0]
    m = len(s)
    if cyc: return sum(s[i] != s[(i+1) % m] for i in range(m))
    return sum(s[i] != s[i+1] for i in range(m-1))

starts = [random.randint(2, 10**7) for _ in range(3000)]
orbs = [orbit(n) for n in starts]
print('orbit lengths (T-steps to 1): mean %.1f max %d' % (sum(map(len, orbs))/len(orbs), max(map(len, orbs))))
import sys
FILT = len(sys.argv)>1
print('filter min x>=1e4:',FILT)
for a in [3, 5, 10, 20, 40, 80]:
    L = 3*a
    cc = collections.Counter(); lc = collections.Counter(); nwin = 0
    for xs in orbs:
        xs = xs[:-1]  # drop final 1
        u = [math.log1p(1/(3*x)) if x & 1 else 0.0 for x in xs]
        for s in range(0, len(xs)-L+1, L):
            seg = u[s:s+L]; Lam = sum(seg)
            if FILT and min(xs[s:s+L]) < 10**4: continue
            if Lam == 0: continue
            # cyclic
            Ua = [sum(seg[(t+i) % L] for i in range(a)) - Lam/3 for t in range(L)]
            cc[changes(Ua, True)] += 1
            # linear
            Ul = [sum(u[s+t:s+t+a]) - Lam/3 for t in range(2*a+1)]
            lc[changes(Ul, False)] += 1
            nwin += 1
    if nwin == 0: continue
    mc = sum(k*v for k, v in cc.items())/nwin; ml = sum(k*v for k, v in lc.items())/nwin
    print('a=%3d windows=%6d  cyclic M: mean %.3f  hist %s' % (a, nwin, mc, dict(sorted(cc.items())[:10])))
    print('        linear changes over 2a+1 pts: mean %.3f (density per a %.3f) hist %s' % (ml, ml/a, dict(sorted(lc.items())[:10])))
