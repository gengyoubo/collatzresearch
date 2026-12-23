# zero sets of weighted second difference at scale (p,qq): z = x - 2 r0 x_p + r0 r1 x_2p, r_i=3^{qq-N_i}
import sys, itertools, pickle
from fractions import Fraction as F
from math import gcd
def T(x):
    # x Fraction with odd denominator
    if x.numerator % 2 == 0: return x/2
    return (3*x+1)/2
def word_const(bits):
    # 2^L x_L = 3^N x + A
    A=0; N=0
    for i,b in enumerate(bits):
        # x_{i+1} = (3^b x_i + b)/2 ; maintain 2^i x_i = 3^N x + A
        if b: A = 3*A + 2**i; N+=1
    return N,A
def zero_set(p,qq,weighted=True):
    L=2*p; M=1<<L; out=[]
    for w in range(1<<L):
        bits=[(w>>i)&1 for i in range(L)]
        N0,A0=word_const(bits[:p]); N1,A1=word_const(bits[p:])
        # x_p = (3^N0 x + A0)/2^p ; x_2p = (3^N1 x_p + A1)/2^p
        if weighted:
            r0=F(3)**(qq-N0); r1=F(3)**(qq-N1)
        else: r0=r1=F(1)
        # z = x -2 r0 (3^N0 x + A0)/2^p + r0 r1 (3^N1 (3^N0 x+A0)/2^p + A1)/2^p
        P=F(2**p)
        alpha = 1 - 2*r0*3**N0/P + r0*r1*3**(N0+N1)/P/P
        beta = -2*r0*A0/P + r0*r1*(3**N1*A0/P + A1)/P
        if alpha==0: out.append(('deg',bits,beta)); continue
        x=-beta/alpha
        # parity check: x ≡ -A_W 3^{-N} mod 2^L
        N,A=word_const(bits)
        num,den=x.numerator,x.denominator
        if den%2==0: continue
        if (num*pow(den,-1,M) + A*pow(3**N,-1,M))%M==0:
            out.append((x,tuple(bits)))
    return out
if __name__=="__main__":
    P=int(sys.argv[1]); wt=sys.argv[2]=='w'
    res={}
    for p in range(1,P+1):
        for qq in range(0,p+1) if wt else [None]:
            zs=zero_set(p,qq,wt)
            res[(p,qq)]=zs
            print(p,qq,len(zs),flush=True)
    pickle.dump(res,open(f"zs_{wt}_{P}.pkl","wb"))
