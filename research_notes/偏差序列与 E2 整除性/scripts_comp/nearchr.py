"""max|h| distribution of divisible words vs (n1,n2)-stratified random words; focus on the cycle-like cell n1=n2=r."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle, random, math
from collections import Counter
from hlib import stats
random.seed(2024)
def rh(p,n):
    s=set(random.sample(range(p),n)); return [1 if k in s else 0 for k in range(p)]
for p,r in [(8,5),(11,7),(16,10),(19,12),(21,13)]:
    _,_,P,B,res,xs=pickle.load(open(f'div_{p}_{r}.pkl','rb'))
    for mode in ('L','W'):
        d=Counter(stats(w,p,mode,r)['maxabs'] for w in res)
        b=Counter()
        for w in res:
            n1,n2=sum(w[:p]),sum(w[p:])
            for _ in range(20): b[stats(rh(p,n1)+rh(p,n2),p,mode,r)['maxabs']]+=1
        N=len(res); NB=sum(b.values())
        print(f"({p},{r}) alpha={mode} N={N}: maxabs dist div:",{k:d[k] for k in sorted(d)}," strat(frac*N):",{k:round(b[k]/NB*N,1) for k in sorted(b)})
    cell=[w for w in res if sum(w[:p])==r and sum(w[p:])==r]
    if cell:
        SD=[stats(w,p,'W',r) for w in cell]
        SB=[stats(rh(p,r)+rh(p,r),p,'W',r) for _ in range(20000)]
        out=[]
        for k in ['maxabs','rng','var','ndist','ac1','palfrac','per']:
            a=[x[k] for x in SD]; bb=[x[k] for x in SB]; ma=sum(a)/len(a); mb=sum(bb)/len(bb)
            sb=math.sqrt(sum((x-mb)**2 for x in bb)/(len(bb)-1)); out.append(f"{k}:{ma:.2f}/{mb:.2f}(z={(ma-mb)/(sb/math.sqrt(len(a))):.1f})")
        print(f"   cell n1=n2=r: {len(cell)} words, min maxabs={min(x['maxabs'] for x in SD)};", ' '.join(out))
        # expected number of cell words with maxabs<=1 (alpha=W) if uniform: frac * C(p,r)^2 / B
        f1=sum(1 for x in SB if x['maxabs']<=1)/len(SB)
        print(f"   uniform-cell frac(maxabs<=1)={f1:.2e}; expected divisible such words = {f1*math.comb(p,r)**2/B:.3f}")
