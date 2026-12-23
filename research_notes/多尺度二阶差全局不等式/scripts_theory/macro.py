# Multi-window sign structure on rational cycles of 3-fold classes S=3a,R=3b with macroscopic height oscillation.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ms import *

def mkword(S,R,modes,shift=0.123):
    beta=R/S
    N=[math.floor(beta*t+sum(A*math.sin(2*math.pi*k*t/S+ph) for (A,k,ph) in modes)+shift) for t in range(S+1)]
    N=[n-N[0] for n in N]
    if N[S]!=R: return None
    w=[N[t+1]-N[t] for t in range(S)]
    if not all(b in (0,1) for b in w): return None
    for d in range(1,S):
        if S%d==0 and w==w[d:]+w[:d]: return None   # not primitive
    return w

def runs(signs):  # cyclic maximal runs of a given sign char
    S=len(signs); out={'-':0,'+':0}
    if len(set(signs))==1: return {signs[0]:S}
    k=next(i for i in range(S) if signs[i]!=signs[i-1])
    seq=signs[k:]+signs[:k]; cur=1
    for i in range(1,S+1):
        if i<S and seq[i]==seq[i-1]: cur+=1
        else:
            ch=seq[i-1]
            if ch in out: out[ch]=max(out[ch],cur)
            cur=1
    return out

def partner(a,b):
    for p in range(1,a):
        for q in (math.floor(p*b/a),math.ceil(p*b/a)):
            if abs(a*q-b*p)==1: return p,q

def analyse(a,b,modes,verbose=True):
    S,R=3*a,3*b
    w=mkword(S,R,modes)
    if w is None: print('  word fail',modes); return
    c=Cyc(w)
    assert c.D>0
    p0,q0=partner(a,b)
    Lam=c.Lam
    T=float(sum(1/xx for xx in c.x))
    hs=[c.pre[t]-R/S*t for t in range(S)]; W=max(hs)-min(hs)
    xs=[float(xx) for xx in c.x]
    print('class 3(%d,%d) modes=%s  W=%.3f  Lam=%.4g  T/Lam=%.3f  partner p0=%d (a q0-b p0=%d)'%(a,b,modes,W,Lam,T/Lam,p0,a*q0-b*p0))
    wins=[]
    for m in range(-2,3):
        for n in range(0,2):
            p=m*p0+n*a; q=m*q0+n*b
            if p<=0 or 2*p>=S: continue
            wins.append((m,n,p,q))
    cen={}
    for (m,n,p,q) in wins:
        two=all(max(H)-min(H)<=1 for H in ([c.Nc(t,i*p)-i*q for i in range(3)] for t in range(S)))
        A=[c.a(p,q,t) for t in range(S)]
        gs=[(A[t]-1)**2+A[t]*(A[(t+p)%S]-A[t]) for t in range(S)]   # exact Fractions
        Cs=[1/A[(t-p)%S]-2+A[t] for t in range(S)]
        cen[(m,n)]=[float(v) for v in Cs]
        gf=[float(v) for v in gs]
        zeros=sum(1 for v in gs if v==0)
        sgn=''.join('+' if v>0 else '-' if v<0 else '0' for v in gs)
        r=runs(sgn)
        Nneg=-sum(v for v in gf if v<0)
        ell=q*math.log(3)-p*math.log(2)
        print('  W(m=%+d,n=%d)=(%d,%d) ell/Lam=%+.3f two-level=%s  sum g/Lam=%+.4f  sumCen/Lam=%+.4f  negfrac=%.3f  maxneg=%d maxpos=%d zeros=%d  N/T=%.3f'%(
            m,n,p,q,ell/Lam,two,sum(gf)/Lam,sum(cen[(m,n)])/Lam,sgn.count('-')/S,r.get('-',0),r.get('+',0),zeros,Nneg/T))
    # pointwise triple identity for window a
    if (0,1) in [(m,n) for (m,n,_,_) in wins]:
        ok=all(c.a(a,b,t)*c.a(a,b,t+a)*c.a(a,b,t+2*a)==1 for t in range(S))
        tri=[float(g(c,a,b,t)+g(c,a,b,t+a)+g(c,a,b,t+2*a)) for t in range(a)]
        print('  window (a,b): a_t a_{t+a} a_{t+2a}=1 exactly: %s ; max triple-sum g = %.3g (<=0 expected)'%(ok,max(tri)))
    # combinations of centered windows
    def comb(cw,label):
        G=[sum(cw.get(k,0)*cen[k][t] for k in cen) for t in range(S)]
        Nn=-sum(v for v in G if v<0); tot=sum(G)
        sg=''.join('+' if v>0 else '-' for v in G); r=runs(sg)
        print('    comb %-28s budget/Lam=%+.4f  Nhat/T=%.3f  maxneg=%d  negfrac=%.3f'%(label,tot/Lam,Nn/T,r.get('-',0),sg.count('-')/S))
    p0w=(-1,0) if (-1,0) in cen else (1,0)
    comb({p0w:1},'p0 alone')
    if (0,1) in cen:
        comb({p0w:1,(0,1):-(p0/a)**2},'p0 - (p0/a)^2 a  [curv=0]')
    comb({k:1 for k in cen},'all admissible, weight 1')
    # least-squares: kill symbols at k=1..K, keep budget sum c*eta^2 =1
    import itertools
    keys=list(cen); ps={(m,n):m*p0+n*a for (m,n) in keys}
    for K in (2,4):
        # minimise sum_k m(w_k)^2 subject to sum c_W m_W^2 = 1 (eta ~ m) -> small linear algebra by brute force grid of Lagrange
        import numpy as np
        M=np.array([[ (1-math.cos(2*math.pi*k*ps[W]/S)) for W in keys] for k in range(1,K+1)])
        e=np.array([ (W[0])**2 for W in keys],dtype=float)
        # min |Mc|^2 s.t. e.c=1  -> c = (M^T M + eps)^-1 e / (e^T(..)^-1 e)
        Hm=M.T@M+1e-9*np.eye(len(keys)); ci=np.linalg.solve(Hm,e); ci/=e@ci
        comb({W:ci[i] for i,W in enumerate(keys)},'LS kill k<=%d'%K)

if __name__=="__main__":
    for (a,b) in [(65,41),(485,306)]:
        for modes in ([(0.2,1,0.37)],[(0.45,1,0.37)],[(0.05,1,0.37),(0.3,3,1.1)],[(0.02,1,0.37)],[(0.2,2,0.5)]):
            analyse(a,b,modes)
