# Multi-scale twisted second differences on Collatz (rational) cycles.
# Exact Fraction arithmetic for identities; floats only for display.
import math, sys
from fractions import Fraction as Fr

def cycle_from_word(w):
    """c_t integers with 2c_{t+1}=3^{w}c_t+wD, x_t=c_t/D."""
    S=len(w); R=sum(w); D=2**S-3**R
    # c_0 = sum_{i: w_i=1} 2^i 3^{R - N(i+1)}  (standard)
    c=0; N=0
    for i,v in enumerate(w):
        N+=v
        if v: c+=2**i*3**(R-N)
    C=[]; x=c
    for v in w:
        C.append(x); assert (3**v*x+v*D)%2==0; x=(3**v*x+v*D)//2
    assert x==C[0]
    return C,D

def word_from_ints(x0, step):
    w=[]; x=x0; seen=[]
    while True:
        seen.append(x); v=x%2; w.append(v); x=step(x)
        if x==x0: return w, seen

class Cyc:
    def __init__(s,w):
        s.w=w; s.S=len(w); s.R=sum(w)
        s.C,s.D=cycle_from_word(w)
        s.x=[Fr(c,s.D) for c in s.C]
        S=s.S
        s.pre=[0]
        for v in w*6: s.pre.append(s.pre[-1]+v)
        s.Lam=S*math.log(2)-s.R*math.log(3)
    def X(s,t): return s.x[t%s.S]
    def Nc(s,t,p):  # number of ones in w[t,t+p), t may be any int, p>=0
        t%=s.S; return s.pre[t+p]-s.pre[t]
    def Y(s,t):     # Y(t)=2^t x_t /3^{N_t}, for t>=0 (N_t from 0)
        return Fr(2**t,3**s.pre[t])*s.X(t)
    def a(s,p,q,t): # a^W_t = 3^{q-N_t(p)} x_{t+p}/x_t = rho Y(t+p)/Y(t)
        return Fr(3**q, 1)/3**s.Nc(t,p)*s.X(t+p)/s.X(t) if True else None

def g(c,p,q,t):   # noncentered z_t/x_t
    a0=c.a(p,q,t); a1=c.a(p,q,t+p); return 1-2*a0+a0*a1
def Cen(c,p,q,t): # centered, middle-normalized: (rho^-1 Y(t-p) - 2Y(t) + rho Y(t+p))/Y(t)
    return 1/c.a(p,q,t-p) - 2 + c.a(p,q,t)
def Z2(c,p,q,t):  # integer layer D*z_t in Z[1/3]
    S=c.S; t%=S
    return c.C[t]-2*Fr(3**q,3**c.Nc(t,p))*c.C[(t+p)%S]+Fr(3**(2*q),3**c.Nc(t,2*p))*c.C[(t+2*p)%S]
def F(z):
    z=Fr(z)
    if z==0: return Fr(0)
    n,d=abs(z.numerator),z.denominator
    while n%2==0: n//=2
    while n%3==0: n//=3
    while d%3==0: d//=3
    return Fr(n,d)

def check_identities(c):
    S=c.S; out=[]
    # operator identities on Y (functions on t>=0)
    def op(coeffs,t):  # coeffs: list of (coef, shift) acting on Y
        return sum(k*c.Y(t+sh) for k,sh in coeffs)
    def mul(A,B):
        d={}
        for k1,s1 in A:
            for k2,s2 in B: d[s1+s2]=d.get(s1+s2,0)+k1*k2
        return [(k,s) for s,k in d.items()]
    def Dt(p,q): return [(Fr(1),0),(-Fr(3**q,2**p),p)]
    p,q,pp,qq=5,3,7,4
    lhs=mul(Dt(p+pp,q+qq),Dt(p+pp,q+qq))
    rp=Fr(3**q,2**p)
    rhs=mul(Dt(p,q),Dt(p,q))+[(2*rp*k,s+p) for k,s in mul(Dt(p,q),Dt(pp,qq))]+[(rp*rp*k,s+2*p) for k,s in mul(Dt(pp,qq),Dt(pp,qq))]
    ok1=all(op(lhs,t)==op(rhs,t) for t in range(S))
    lhs2=mul(Dt(2*p,2*q),Dt(2*p,2*q)); D2=mul(Dt(p,q),Dt(p,q))
    rhs2=D2+[(2*rp*k,s+p) for k,s in D2]+[(rp*rp*k,s+2*p) for k,s in D2]
    ok2=all(op(lhs2,t)==op(rhs2,t) for t in range(S))
    # Y increments
    ok3=all(c.Y(t+1)-c.Y(t)==Fr(c.w[t%S]*2**t,3**c.pre[t+1]) for t in range(2*S))
    # Z2 = D*z, z=(x_t/Y_t)*(D~^2 Y)(t)
    ok4=all(Z2(c,p,q,t)==c.D*g(c,p,q,t)*c.X(t) for t in range(S))
    # exact sums
    for (P,Q) in [(p,q),(pp,qq),(1,1),(2,1)]:
        sg=sum(g(c,P,Q,t) for t in range(S)); sa=sum((c.a(P,Q,t)-1)*(c.a(P,Q,t+P)-1) for t in range(S))
        sc=sum(Cen(c,P,Q,t) for t in range(S)); sh=sum(c.a(P,Q,t)+1/c.a(P,Q,t)-2 for t in range(S))
        out.append((P,Q,sg==sa,sc==sh,float(sc)>0))
    # mixed
    sm=sum(1-c.a(p,q,t)-c.a(pp,qq,t)+c.a(p+pp,q+qq,t) for t in range(S))
    sm2=sum((c.a(p,q,t)-1)*(c.a(pp,qq,t+p)-1) for t in range(S))
    return ok1,ok2,ok3,ok4,out,sm==sm2

if __name__=="__main__":
    import random
    random.seed(1)
    for trial in range(5):
        S=random.randint(15,30)
        while True:
            w=[random.randint(0,1) for _ in range(S)]
            if 0<sum(w)<S and 2**S!=3**sum(w): break
        c=Cyc(w)
        print('S',S,'R',sum(w),'D>0' if c.D>0 else 'D<0',check_identities(c))
