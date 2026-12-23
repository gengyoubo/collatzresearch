"""Closure of the E2-divisible set under symmetries, and isolation under single swaps / single h-shifts."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle
from christoffel import ordP, swaps
for p,r in [(8,5),(11,7),(16,10),(19,12)]:
    _,_,P,B,res,xs=pickle.load(open(f'div_{p}_{r}.pkl','rb'))
    S=set(tuple(w) for w in res)
    rev=sum(1 for w in S if tuple(reversed(w)) in S)
    hs=sum(1 for w in S if w[p:]+w[:p] in S)
    cyc=sum(1 for w in S if w[1:]+w[:1] in S)
    # single swaps / any single-bit flip
    sw0=0; swn=0; fl0=0; fln=0
    for w in res:
        for v in swaps(w):
            swn+=1; sw0+= (ordP(v,p,r)==0)
        for i in range(2*p):
            v=w[:]; v[i]^=1; fln+=1; fl0+=(tuple(v) not in S)
    print(f"({p},{r}) N={len(S)} expected-by-chance~{len(S)**2/4**p:.2f}: reversal-closed {rev}, half-swap-closed {hs}, rotation-by-1 closed {cyc}; "
          f"single swaps keeping P|C: {swn-sw0}/{swn}; single bit flips staying divisible: {fln-fl0}/{fln}")
