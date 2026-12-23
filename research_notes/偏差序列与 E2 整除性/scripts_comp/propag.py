"""Zero propagation: if w_t=w_{t+p}=w_{t+2p}=0 then z_{t+1}=z_t/2 (n1,n12 unchanged, all x halved).
Check: among divisible words w with rotation w[1:]+w[:1] divisible, how many have w0=wp=0 and next bit of x* (bit 2p) =0,
and is the rotated zero exactly T(x*)?"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle
from fractions import Fraction as F
from hlib import BC
def T(x): return (3*x+1)/2 if x.numerator&1 else x/2
def bit(x,k):
    for _ in range(k): x=T(x)
    return x.numerator&1
for p,r in [(8,5),(11,7),(16,10),(19,12)]:
    _,_,P,B,res,xs=pickle.load(open(f'div_{p}_{r}.pkl','rb'))
    S={tuple(w):x for w,x in zip(res,xs)}
    tot=mech=same=0; succ_zero=0; pred=0
    for w,x in zip(res,xs):
        v=tuple(w[1:]+w[:1])
        if v in S:
            tot+=1
            if w[0]==0 and w[p]==0 and bit(x,2*p)==0: mech+=1
            if S[v]==T(x): same+=1
        # predicted: next window zero iff (bits t,t+p,t+2p all 0) or other coincidence
        nxt=tuple(w[1:]+[bit(x,2*p)])
        if nxt in S and S[nxt]==T(x): succ_zero+=1
        if w[0]==0 and w[p]==0 and bit(x,2*p)==0: pred+=1
    print(f"({p},{r}) rotation-closed {tot}: with w0=wp=w2p=0 {mech}, rotated zero == T(x*) {same}; successor window also zero {succ_zero}, predicted by 000-rule {pred}")
