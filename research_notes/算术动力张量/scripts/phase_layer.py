# -*- coding: utf-8 -*-
"""Phase layer: Re Z(t), the cost of translation invariance, and zero-anchored statistics.

A. translation-invariant census: missed residues, moments of n_r (= polyspectral masses),
   distribution of Re Z(t), numerical check that the bispectrum is shift-invariant.
B. phase alignment  A(w) = (1/S)|sum_i e_D(c(sigma^i w))|.  D | c(w) => A(w) = 1.
C. the dynamical frequencies t = 3^k 2^{-d} - 1 : is |Z| special there?
"""
import math, random, cmath
import numpy as np

def c_of(ones, R):
    return sum(3**(R-1-k) * (1 << j) for k, j in enumerate(ones))

def family_counts(S, R, D):
    W = [[(3**(R-1-k) * pow(2, j, D)) % D for j in range(S)] for k in range(R)]
    chunks = []; last = np.array(W[R-1], dtype=np.int64)
    def rec(k, start, acc):
        if k == R-1:
            chunks.append((last[start:] + acc) % D); return
        Wk = W[k]
        for j in range(start, S - (R - k) + 1):
            rec(k+1, j+1, (acc + Wk[j]) % D)
    rec(0, 0, 0)
    return np.bincount(np.concatenate(chunks), minlength=D).astype(np.int64)

def bell_moment(lam, k):
    """E[X^k] for X ~ Poisson(lam) (Touchard)."""
    # Stirling numbers of the second kind
    S2 = [[0]*(k+1) for _ in range(k+1)]; S2[0][0] = 1
    for n in range(1, k+1):
        for j in range(1, n+1):
            S2[n][j] = j*S2[n-1][j] + S2[n-1][j-1]
    return sum(S2[k][j]*lam**j for j in range(k+1))

def partA(cases):
    print("=== A. what the translation-invariant data says ===")
    print("miss = #{r : n_r = 0}; Pois predicts D*exp(-N/D). mu_k = sum_r n_r^k / (D*Bell_k)")
    print(f"{'S':>3}{'R':>4}{'D':>10}{'N':>9}{'N/D':>7}{'miss/D':>8}{'Pois':>8}"
          f"{'mu2':>7}{'mu3':>7}{'mu4':>7}{'ReZ mean':>10}{'ReZ std':>9}{'/sqrt(N/2)':>11}"
          f"{'skew':>7}{'frac<0':>8}")
    out = {}
    for (S, R) in cases:
        D = 2**S - 3**R
        if D <= 1: continue
        cnt = family_counts(S, R, D); N = int(cnt.sum()); lam = N/D
        miss = int((cnt == 0).sum())
        mu = []
        for k in (2, 3, 4):
            mu.append(float((cnt.astype(np.float64)**k).sum())/(D*bell_moment(lam, k)))
        Z = np.fft.rfft(cnt.astype(np.float64))
        re = np.real(Z)[1:]                      # t = 1..(D-1)/2, D odd
        m, sd = float(re.mean()), float(re.std())
        skew = float(((re-m)**3).mean()/sd**3) if sd > 0 else 0.0
        frac = float((re < 0).mean())
        print(f"{S:>3}{R:>4}{D:>10}{N:>9}{lam:>7.3f}{miss/D:>8.4f}{math.exp(-lam):>8.4f}"
              f"{mu[0]:>7.3f}{mu[1]:>7.3f}{mu[2]:>7.3f}{m:>10.3f}{sd:>9.1f}"
              f"{sd/math.sqrt(N/2):>11.3f}{skew:>7.3f}{frac:>8.4f}")
        out[(S,R)] = (D, N, Z)
    print()
    # the forced mean of Re Z over t != 0  is (D*n0 - N)/(D-1) ; with n0 = 0 it is -N/(D-1)
    print("forced mean of Re Z(t) over t != 0 when n0 = 0 is -N/(D-1); compare 'ReZ mean' above")
    print("(the printed mean is over t = 1..(D-1)/2 only, which equals the same value)")
    print()
    return out

def partA2(S, R):
    """bispectrum: shift-invariance, and its total mass = D^2 * sum n_r^3."""
    D = 2**S - 3**R
    cnt = family_counts(S, R, D); N = int(cnt.sum())
    Z = np.fft.fft(cnt.astype(np.float64))
    a = 7
    cnt2 = np.roll(cnt, a)                       # c -> c + a
    Z2 = np.fft.fft(cnt2.astype(np.float64))
    worst = 0.0
    rng = random.Random(1)
    for _ in range(200):
        s = rng.randrange(1, D); t = rng.randrange(1, D)
        B1 = Z[s]*Z[t]*np.conj(Z[(s+t) % D])
        B2 = Z2[s]*Z2[t]*np.conj(Z2[(s+t) % D])
        worst = max(worst, abs(B1-B2)/max(abs(B1), 1e-12))
    m3 = float((cnt.astype(np.float64)**3).sum())
    print(f"=== A2. bispectrum, S={S}, R={R}, D={D} ===")
    print(f"  max relative |B(s,t) - B_shifted(s,t)| over 200 random (s,t) : {worst:.2e}")
    print(f"  sum_{{s,t}} B(s,t) / D^2 = {float(np.real(Z.sum()**2*np.conj(Z.sum()))/D**2):.6g}"
          f"   vs  sum_r n_r^3 = {m3:.6g}")
    print()

def christoffel(S, R):
    return [(((i+1)*R)//S) - ((i*R)//S) for i in range(S)]

def align(w, D):
    """|sum_i e_D(c(sigma^i w))|^2 ; equals S^2 iff all rotations agree mod D."""
    S = len(w); R = sum(w); tot = 0j
    for p in range(S):
        ww = w[p:]+w[:p]
        cc = c_of([t for t, b in enumerate(ww) if b], R) % D
        tot += cmath.exp(2j*math.pi*cc/D)
    return abs(tot)**2

def lz(w):
    s=''.join(map(str,w)); i,n,c=0,len(s),0; seen=set()
    while i<n:
        for ln in range(1,n-i+1):
            if s[i:i+ln] not in seen:
                seen.add(s[i:i+ln]); i+=ln; c+=1; break
        else:
            c+=1; break
    return c

def partB(cases, ntrials=600, seed=17):
    print("=== B. phase alignment of the rotation orbit ===")
    print("mean|sum_i e_D(c(sigma^i w))|^2 / S :  = 1 random phases, = S perfect alignment,")
    print("                                       -> 1/S would be complete cancellation")
    print(f"{'S':>4}{'R':>4}{'D':>12}{'rnd':>8}{'christoffel':>12}{'block':>8}"
          f"{'max A (rnd)':>12}{'corr(LZ,A2)':>12}")
    rng = random.Random(seed)
    for (S, R) in cases:
        D = 2**S - 3**R
        if D <= 1: continue
        vals, lzs = [], []
        for _ in range(ntrials):
            ones = sorted(rng.sample(range(S), R)); w=[0]*S
            for j in ones: w[j]=1
            vals.append(align(w, D)); lzs.append(lz(w))
        ch = christoffel(S, R)
        bl = [1]*R + [0]*(S-R)
        vch = align(ch, D)/S if sum(ch)==R else float('nan')
        mx, my = sum(lzs)/len(lzs), sum(vals)/len(vals)
        num = sum((a-mx)*(b-my) for a,b in zip(lzs,vals))
        den = math.sqrt(sum((a-mx)**2 for a in lzs)*sum((b-my)**2 for b in vals))
        print(f"{S:>4}{R:>4}{D:>12}{my/S:>8.3f}{vch:>12.3f}{align(bl,D)/S:>8.3f}"
              f"{max(vals)/S**2:>12.4f}{(num/den if den else 0):>+12.3f}")
    print()

def partC(S, R):
    """|Z| at the dynamical frequencies t = 3^k 2^{-d} - 1 vs the overall distribution."""
    D = 2**S - 3**R
    cnt = family_counts(S, R, D); N = int(cnt.sum())
    Z = np.abs(np.fft.rfft(cnt.astype(np.float64))); half = len(Z)
    inv2 = pow(2, -1, D)
    ts = set()
    for d in range(1, S+1):
        for k in range(0, d+1):
            t = (pow(3, k, D)*pow(inv2, d, D) - 1) % D
            if t: ts.add(min(t, D-t))
    ts = sorted(x for x in ts if x < half)
    vals = np.array([Z[t] for t in ts])
    allv = Z[1:]
    print(f"=== C. dynamical frequencies t = 3^k 2^(-d) - 1, S={S}, R={R}, D={D} ===")
    print(f"  count {len(ts)} of {half-1} frequencies ({len(ts)/(half-1):.2e} of the spectrum)")
    print(f"  |Z| at dynamical t : mean {vals.mean():.1f}, max {vals.max():.1f}"
          f"   ({vals.mean()/math.sqrt(N):.3f}, {vals.max()/N:.4f} of sqrt(N), N)")
    print(f"  |Z| overall        : mean {allv.mean():.1f}, max {allv.max():.1f}"
          f"   ({allv.mean()/math.sqrt(N):.3f}, {allv.max()/N:.4f})")
    print(f"  ratio of means = {vals.mean()/allv.mean():.3f}")
    print()

if __name__ == '__main__':
    partA([(13,8),(16,10),(21,13),(24,15),(25,15),(26,16)])
    partA2(13, 8)
    partB([(13,8),(16,10),(21,13),(24,15),(32,20),(48,30),(85,53)])
    partC(21, 13); partC(24, 15)
