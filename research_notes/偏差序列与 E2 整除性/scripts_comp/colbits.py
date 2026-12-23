"""Column statistics: are bits at positions (k, k+p) correlated in divisible words?  pair (w_k,w_{k+p}) frequencies."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle
from collections import Counter
from xlist import fate
for p,r in [(8,5),(11,7),(16,10),(19,12)]:
    _,_,P,B,res,xs=pickle.load(open(f'div_{p}_{r}.pkl','rb'))
    gen=[w for w,x in zip(res,xs) if fate(x,2*p)[1] is None]
    N=len(gen)
    f00=[sum(1 for w in gen if w[k]==0 and w[k+p]==0)/N for k in range(p)]
    eq=[sum(1 for w in gen if w[k]==w[k+p])/N for k in range(p)]
    ones=[sum(w[k] for w in gen)/N for k in range(2*p)]
    print(f"({p},{r}) GEN N={N}: P(w_k=w_k+p=0) by k:",[round(v,2) for v in f00])
    print(f"      P(w_k==w_k+p) by k:",[round(v,2) for v in eq])
    print(f"      P(w_k=1) by k:",[round(v,2) for v in ones])
