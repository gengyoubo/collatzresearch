# -*- coding: utf-8 -*-
import math, cmath, random, itertools
import numpy as np
from phase_layer import family_counts

def c_of(ones, R): return sum(3**(R-1-k)*(1<<j) for k,j in enumerate(ones))
def cw(w):
    R=sum(w); return c_of([t for t,b in enumerate(w) if b], R)
def align(w, D):
    S=len(w); tot=0j
    for p in range(S):
        ww=w[p:]+w[:p]
        tot += cmath.exp(2j*math.pi*(cw(ww)%D)/D)
    return abs(tot)/S

# --- Theorem 4.1 on words that ARE zeros (known integer cycles) ---
print("Theorem 4.1:  A(w) = 1  <=>  D | c(w)   (R < S)")
cases = []
for k in (1,2,3,4):
    cases.append(("trivial (10)^%d"%k, [1,0]*k))
for k in (1,2,3):
    cases.append(("-5 cycle (011)^%d"%k, [0,1,1]*k))
cases.append(("-17 cycle", [0,0,0,1,1,1,1,0,1,1,1]))
for name,w in cases:
    S=len(w); R=sum(w); D=2**S-3**R
    if D==0 or abs(D)==1 or R>=S: print(f"  {name:>20}: skipped (D={D}, R={R}, S={S})"); continue
    Dd=abs(D); print(f"  {name:>20}: S={S} R={R} D={D:>9}  D|c = {cw(w)%Dd==0}   A(w) = {align(w,Dd):.12f}")

# non-zero words must have A < 1
rng=random.Random(2); worst=0.0
for _ in range(2000):
    S=rng.randint(6,26); R=rng.randint(2,S-1); D=2**S-3**R
    if D<=1: continue
    ones=sorted(rng.sample(range(S),R)); w=[0]*S
    for j in ones: w[j]=1
    if cw(w)%D: worst=max(worst, align(w,D))
print(f"  max A(w) over 2000 random non-zero words: {worst:.6f}  (must be < 1)")

# --- rho_v identity ---
S,R=13,8; D=2**S-3**R
cnt=family_counts(S,R,D); N=int(cnt.sum())
Z=np.fft.fft(cnt.astype(np.float64))
print(f"\nrho_v identity, S={S} R={R} D={D} N={N}, N^2/D = {N*N/D:.1f}")
for v in (2,3,5,1234):
    direct=0
    for r in range(D):
        if cnt[r]: direct += int(cnt[r])*int(cnt[(v*r)%D])
    four = np.real(sum(Z[t]*np.conj(Z[(t*v)%D]) for t in range(D)))/D
    print(f"  v={v:>5}: direct {direct:>9}   fourier {four:>12.1f}   ratio to N^2/D = {direct/(N*N/D):.3f}")
