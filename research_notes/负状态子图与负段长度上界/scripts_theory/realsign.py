# Sign structure of I_t = sum l_i A_i x_{t+ip} on actual (rational) cycles, two-level windows.
import math, sys
def word(S,R,amp,phase=0.37,shift=0.123):
    beta=R/S
    N=[math.floor(beta*t+amp*math.sin(2*math.pi*t/S+phase)+shift) for t in range(S+1)]
    N=[n-N[0] for n in N]
    assert N[S]==R
    w=[N[t+1]-N[t] for t in range(S)]
    assert all(b in (0,1) for b in w)
    return w
def analyse(w,p,q):
    S=len(w);R=sum(w);D=2**S-3**R
    c=0
    for i,v in enumerate(w): c=3**v*c+(v<<i)
    # c here is c_0 up to the standard normalization: verify recursion closes
    C=[]
    x=c
    for v in w:
        C.append(x); x=(3**v*x+v*D)//2
    assert x==C[0]
    pre=[0]
    for v in w+w+w: pre.append(pre[-1]+v)
    beta=R/S
    h=[pre[t]-beta*t for t in range(S)]
    W=max(h)-min(h)
    signs=[];two=True;I_over_x=[]
    for t in range(S):
        H=[pre[t+i*p]-pre[t]-i*q for i in range(3)]
        if max(H)-min(H)>1: two=False
        A=[3**(max(H)-Hi) for Hi in H]
        ID=A[0]*C[t]-2*A[1]*C[(t+p)%S]+A[2]*C[(t+2*p)%S]
        signs.append((ID>0)-(ID<0))
        I_over_x.append(ID/(A[0]*C[t]))   # = g_t
    # runs of negative signs (cyclic)
    runs=[];cur=0
    s2=signs+signs
    start=signs.index(1) if 1 in signs else 0
    seq=signs[start:]+signs[:start]
    for s in seq:
        if s<0: cur+=1
        else:
            if cur: runs.append(cur)
            cur=0
    if cur: runs.append(cur)
    g=I_over_x
    T=sum(D/ci for ci in C)
    N=sum(-gi for gi in g if gi<0)
    Lam=S*math.log(2)-R*math.log(3)
    return dict(S=S,R=R,p=p,q=q,W=round(W,3),twolevel=two,neg_frac=round(signs.count(-1)/S,3),
                nruns=len(runs),maxrun=max(runs) if runs else 0,
                sumg_over_4Lam=round(sum(g)/(4*Lam),4),N_over_T=round(N/T,4))
def partner(S,R):
    # short window with q*S - p*R = +-g minimal, p < S/2
    best=None
    for p in range(1,S//2+1):
        q=round(p*R/S)
        e=abs(q*S-p*R)
        if best is None or e<best[0] or (e==best[0] and p<best[1]): best=(e,p,q)
    return best[1],best[2]
for (S,R) in [(65,41),(485,306),(1054,665),(1539,971)]:
    D=2**S-3**R
    if D<=0: print(S,R,'D<0');continue
    p,q=partner(S,R)
    for amp in (0.0,0.2,0.3,0.45):
        try: w=word(S,R,amp)
        except AssertionError: print('skip',S,R,amp);continue
        print(analyse(w,p,q))
