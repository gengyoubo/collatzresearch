import numpy as np, math, itertools
from math import comb, log2, gcd

print("="*80)
print("(1) THE OBJECT BEFORE PROJECTION: the word-map as an affine map of the adeles")
print("    A_w : x -> lam*x + mu,   lam = 3^R/2^S,  mu = c(w)/2^S,  fixed point xi = c/D")
print("="*80)
for S,R in [(13,8),(16,10),(20,12),(22,13)]:
    D=2**S-3**R
    print(f"  S={S} R={R} D={D}={ {p:0 for p in []} if False else ''}", end="")
    fs=[]; n=D
    for p in range(2,100000):
        while n%p==0: fs.append(p); n//=p
        if p*p>n: break
    if n>1: fs.append(n)
    print(f"{'*'.join(map(str,fs))}")
    print(f"     |lam-1|_inf = |D|/2^S = {abs(D)/2**S:.6e}   (eps*ln2 = {(S-R*1.5849625007211562)*math.log(2):.6e})")
    for p in sorted(set(fs)):
        print(f"     at p={p:<8}: 3^R/2^S mod p = {pow(3,R,p)*pow(pow(2,S,p),-1,p)%p}  -> lam = 1 exactly: "
              f"{pow(3,R,p)*pow(pow(2,S,p),-1,p)%p==1}")
print("  => at EVERY p | D the word-map is exactly a translation (lam = 1);")
print("     at infinity it is a near-translation with defect |D|/2^S ~ eps*ln2.")
print("     The SAME number D is the archimedean defect and the finite-place modulus.")
print("     That is the object before projection; log-layer sees log D, ring-layer sees D as a modulus.")

print()
print("="*80)
print("(2) JOINT TEST.  For every word: the two coordinates of the fixed point xi = c/D")
print("      finite part   delta(w) = log gcd(c,D) / log|D|      (cycle: delta = 1)")
print("      arch part     a(w)     = log2( c / |D| )            (cycle: a = log2 x > 68)")
print("    Is the corner {delta = 1, a large} forbidden by a FRONTIER?")
print("="*80)
pc=np.zeros(1,dtype=np.int8)
for k in range(24): pc=np.concatenate([pc,pc+np.int8(1)])
for S in [16,18,20,22,24]:
    R=max(r for r in range(1,S) if 2**S-3**r>0)
    D=2**S-3**R
    c=np.zeros(1,dtype=np.int64)
    for k in range(S):
        c=np.concatenate([c,3*c+np.int64(2**k)])      # EXACT c, fits in int64
    cv=c[pc[:1<<S]==R]
    g=np.gcd(cv,np.int64(D))
    delta=np.log(g.astype(float))/math.log(D)
    a=np.log2(cv.astype(float))-log2(D)
    print(f"  S={S} R={R} D={D}  N={len(cv)}   a range [{a.min():.2f}, {a.max():.2f}]")
    print(f"     {'delta >= t':>12}{'#words':>9}{'max a':>9}{'mean a':>9}   (all words: max a = %.2f)"%a.max())
    for t in [0.0,0.2,0.4,0.6,0.8,0.9]:
        m=delta>=t
        if m.sum():
            print(f"     {t:>12.1f}{int(m.sum()):>9}{a[m].max():>9.2f}{a[m].mean():>9.2f}")
    del c,cv,g
print("  if 'max a' collapsed as t -> 1 there would be a frontier forbidding the corner.")
