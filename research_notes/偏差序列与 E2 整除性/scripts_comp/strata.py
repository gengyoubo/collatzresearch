"""(a) per-(n1,n2) stratum: observed divisible count vs C(p,n1)C(p,n2)/B (Poisson chi2);
(b) re-test of h mod 3 in (19,12) with fresh seeds."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle, random, math
from math import comb
from collections import Counter
from hlib import stats, hseq, LOG23
from xlist import fate
for p,r in [(8,5),(11,7),(16,10),(19,12)]:
    _,_,P,B,res,xs=pickle.load(open(f'div_{p}_{r}.pkl','rb'))
    gen=[w for w,x in zip(res,xs) if fate(x,2*p)[1] is None]
    obs=Counter((sum(w[:p]),sum(w[p:])) for w in gen)
    chi=0; df=0; cells=[]
    # pool cells with expectation >=5
    for n1 in range(p+1):
        for n2 in range(p+1):
            e=comb(p,n1)*comb(p,n2)/B
            if e>=5: chi+=(obs[(n1,n2)]-e)**2/e; df+=1
    o_rr=obs[(r,r)]; e_rr=comb(p,r)**2/B
    o_n12=sum(v for (a,b),v in obs.items() if a+b==2*r); e_n12=comb(2*p,2*r)/B
    print(f"({p},{r}) GEN={len(gen)} chi2={chi:.1f} on {df} cells(e>=5); cell(r,r): obs {o_rr} exp {e_rr:.2f}; n12=2r: obs {o_n12} exp {e_n12:.2f}")
# (b)
p,r=19,12
_,_,P,B,res,xs=pickle.load(open('div_19_12.pkl','rb'))
gen=[w for w,x in zip(res,xs) if fate(x,2*p)[1] is None]
def m3(w,a):
    h,_=hseq(w,a); return Counter(x%3 for x in h)
for a,name in ((LOG23,'L'),(p/r,'W')):
    D=Counter()
    for w in gen: D+=m3(w,a)
    for seed in (1,2,3):
        random.seed(seed); S=Counter()
        for w in gen:
            n1,n2=sum(w[:p]),sum(w[p:])
            for _ in range(10):
                s1=set(random.sample(range(p),n1)); s2=set(random.sample(range(p),n2))
                v=[1 if k in s1 else 0 for k in range(p)]+[1 if k in s2 else 0 for k in range(p)]
                S+=m3(v,a)
        td=sum(D.values()); ts=sum(S.values())
        print(f"alpha={name} seed={seed} div h mod3 frac:",[round(D[i]/td,4) for i in range(3)]," strat:",[round(S[i]/ts,4) for i in range(3)])
