# LLL tradeoff: lattice rows (A*e_t, c_t); find short lambda with small nonzero |sum l_t c_t|/|D|.
import random, math, sys, time
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
def cyc(w):
    S=len(w); K=w.count('1'); D=2**S-3**K
    r=0
    for j,ch in enumerate(w):
        if ch=='1': r=3*r+2**j
    c=[r]
    for j in range(S-1):
        nx=3*c[-1]+D if w[j]=='1' else c[-1]
        assert nx%2==0; c.append(nx//2)
    return S,K,D,c
def tradeoff(w,As):
    S,K,D,c=cyc(w); G=math.gcd(c[0],abs(D)); b=abs(D)//G
    out=[]
    for A in As:
        rows=[[A if i==j else 0 for j in range(S)]+[c[i]] for i in range(S)]
        M=DomainMatrix([[ZZ(x) for x in r] for r in rows],(S,S+1),ZZ).lll()
        best=None; kmax=0
        for r in M.to_Matrix().tolist():
            lam=[int(x)//A for x in r[:S]]; V=int(r[S])
            if V==0: kmax=max(kmax,max(abs(x) for x in lam)); continue
            cand=(abs(V)/abs(D), max(abs(x) for x in lam), sum(1 for x in lam if x))
            if best is None or cand[0]<best[0]: best=cand
        out.append((A,best,kmax))
    return S,K,D,b,out
if __name__=='__main__':
    random.seed(1)
    words=[]
    for S in (12,16,20,22,26,30):
        n=0
        while n<6:
            K=random.randint(1,S-1); 
            if 2**S<=3**K: continue
            l=['1']*K+['0']*(S-K); random.shuffle(l); w=''.join(l)
            words.append(w); n+=1
    words+=['0000111111011','0001001111111011','00100111010111','01011011','00111']
    t=time.time()
    for w in words:
        S,K,D,b,out=tradeoff(w,[2**j for j in (0,4,8,12,16,24,32,48)])
        print(f"S={S} K={K} D={D} log2b={math.log2(b):.1f} w={w}")
        for A,best,kmax in out:
            F,linf,supp=best
            print(f"   A=2^{int(math.log2(A)):2d}: best nonzero |L|={F:.3e} (b*|L|={F*b:.4g}) |lam|inf={linf} supp={supp}; kernel vec max|lam|={kmax}")
    print('time',time.time()-t)
