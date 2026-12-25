import numpy as np, math
from math import log2, comb
print("="*80)
print("(3) ARE THE TWO COORDINATES INDEPENDENT?   (the frontier in (2) may be a")
print("    small-sample artifact: the MEAN of a barely moved while N dropped 10^4-fold)")
print("="*80)
pc=np.zeros(1,dtype=np.int8)
for k in range(24): pc=np.concatenate([pc,pc+np.int8(1)])
for S in [16,18,20,22,24]:
    R=max(r for r in range(1,S) if 2**S-3**r>0)
    D=2**S-3**R
    c=np.zeros(1,dtype=np.int64)
    for k in range(S):
        c=np.concatenate([c,3*c+np.int64(2**k)])
    cv=c[pc[:1<<S]==R]; del c
    g=np.gcd(cv,np.int64(D))
    a=np.log2(cv.astype(float))-log2(D)
    lg=np.log(g.astype(float))/math.log(D)
    r=np.corrcoef(lg,a)[0,1]
    # conditional mean of a for each distinct gcd value (controls for sample size)
    vals=sorted(set(g.tolist()))
    print(f"  S={S} R={R} D={D}: corr(delta, a) = {r:+.4f}   mean a = {a.mean():.3f}  sd = {a.std():.3f}")
    print(f"     {'gcd':>12}{'delta':>8}{'#words':>9}{'mean a':>9}{'z of mean':>11}{'max a':>8}")
    for v in vals:
        m=(g==v); n=int(m.sum())
        z=(a[m].mean()-a.mean())/(a.std()/math.sqrt(n))
        print(f"     {v:>12}{math.log(v)/math.log(D):>8.3f}{n:>9}{a[m].mean():>9.3f}{z:>11.2f}{a[m].max():>8.2f}")
    # null: does restricting to a RANDOM subset of the same size reproduce the 'frontier'?
    rng=np.random.default_rng(0)
    for v in vals[-2:]:
        n=int((g==v).sum())
        mx=[a[rng.choice(len(a),n,replace=False)].max() for _ in range(300)]
        print(f"     null for n={n}: random-subset max a = {np.mean(mx):.2f} +- {np.std(mx):.2f}"
              f"   observed (gcd={v}) = {a[g==v].max():.2f}")
    del cv,g,a
