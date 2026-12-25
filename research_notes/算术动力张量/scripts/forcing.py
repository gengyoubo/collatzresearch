import numpy as np, math, itertools
from math import comb, log2, gcd
from fractions import Fraction

def cval(wv):
    S=len(wv); return sum(3**sum(wv[i+1:])*2**i for i in range(S) if wv[i])

def blocks(wv):
    """maximal runs of ones: list of (p, a, T) = start, length, #ones strictly after the block"""
    S=len(wv); out=[]; i=0
    while i<S:
        if wv[i]:
            j=i
            while j<S and wv[j]: j+=1
            out.append((i, j-i, sum(wv[j:]))); i=j
        else: i+=1
    return out

print("="*74)
print("(1) BLOCK IDENTITY   c(w) = sum_b 3^T_b * 2^p_b * (3^a_b - 2^a_b)")
print("="*74)
import random
random.seed(1)
bad=0
for trial in range(4000):
    S=random.randint(2,24); wv=[random.randint(0,1) for _ in range(S)]
    lhs=cval(wv)
    rhs=sum(3**T * 2**p * (3**a - 2**a) for (p,a,T) in blocks(wv))
    if lhs!=rhs: bad+=1
print(f"  checked 4000 random words, mismatches = {bad}")
wv=[int(c) for c in '0111001101']
print(f"  example w=0111001101 : blocks (p,a,T) = {blocks(wv)}")
print(f"    c = {cval(wv)} = " + " + ".join(f"3^{T}*2^{p}*(3^{a}-2^{a})" for p,a,T in blocks(wv)))
print(f"  => a word with rho blocks gives an S-unit expression with exactly 2*rho monomials.")
print(f"     The cycle equation  m*2^S - m*3^R - c(w) = 0  then has 2*rho + 2 terms.")

print()
print("="*74)
print("(2) rho-STRATIFICATION: how much does 'bounded number of S-unit terms' cover?")
print("="*74)
# words of length S, R ones, rho blocks:  C(R-1,rho-1) * C(S-R+1,rho)
for S,R in [(16,10),(21,13),(24,15)]:
    tot=comb(S,R); chk=sum(comb(R-1,r-1)*comb(S-R+1,r) for r in range(1,min(R,S-R+1)+1))
    # brute check
    import numpy as np
    cnt={}
    for js in itertools.combinations(range(S),R):
        rho=1+sum(1 for k in range(1,R) if js[k]-js[k-1]>1)
        cnt[rho]=cnt.get(rho,0)+1
    ok=all(cnt.get(r,0)==comb(R-1,r-1)*comb(S-R+1,r) for r in range(1,R+1))
    md=max(cnt,key=lambda r:cnt[r])
    print(f"  S={S} R={R}: C(S,R)={tot}, formula sum={chk}, formula matches enumeration: {ok}, modal rho={md} ({md/S:.3f} S)")
print()
print("  fraction of words with rho <= rho0, at the critical R (log2 of it):")
print(f"  {'S':>6}{'R':>6}{'modal rho':>11}{'rho<=10':>12}{'rho<=91':>12}{'rho<=S/8':>12}")
for S in [100,250,500,1000,2000]:
    R=round(S*math.log(2)/math.log(3)); tot=comb(S,R)
    def frac(r0):
        s=sum(comb(R-1,r-1)*comb(S-R+1,r) for r in range(1,min(r0,R,S-R+1)+1))
        return log2(s)-log2(tot) if s>0 else float('-inf')
    modal=max(range(1,min(R,S-R+1)+1), key=lambda r: comb(R-1,r-1)*comb(S-R+1,r))
    print(f"  {S:>6}{R:>6}{modal:>11}{frac(10):>12.1f}{frac(91):>12.1f}{frac(S//8):>12.1f}")
print("  (entries are log2 of the fraction; modal rho ~ R(S-R+1)/S ~ 0.23 S)")
print()
print("  conversely: rho <= rho0 forces S small, because rho <= min(R, S-R+1):")
for r0 in [20,50,91,200]:
    # at critical R, S-R+1 ~ 0.369 S + 1 ; need min(R, S-R+1) could still exceed rho0 only if S large
    Smax = int((r0-1)/(1-math.log(2)/math.log(3)))
    print(f"    rho <= {r0:>3}  covers ALL words only for S <= {Smax}   (since S-R+1 <= rho0)")
