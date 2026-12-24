import math, sys
from sympy import primerange
# exact count of {5..97}-smooth and 97-smooth integers in [2^71, 2^72]
def cnt(x, ps, k):
    # numbers <= x composed of ps[0..k]
    if x < 1: return 0
    if k == 0:
        p=ps[0]; c=0; v=1
        while v<=x: c+=1; v*=p
        return c
    p=ps[k]; s=0; v=1
    while v<=x:
        s+=cnt(x//v, ps, k-1); v*=p
    return s
def cnt23(x):  # 2,3-smooth via formula
    c=0; t=1
    while t<=x:
        c+= (x//t).bit_length(); t*=3
    return c
P=97
ps=list(primerange(5,P+1))
for (a,b) in [(40,41),(50,51),(60,61),(71,72)]:
    lo,hi=2**a,2**b
    c=cnt(hi,ps,len(ps)-1)-cnt(lo-1,ps,len(ps)-1)
    dens=c/((hi-lo)/3)
    print(f"[2^{a},2^{b}] #{{5..97}}-smooth={c}, density among n coprime to 6 = {dens:.3e}", flush=True)
# Dickman rho
h=1e-4
N=int(12/h)+1
rho=[1.0]*N
for i in range(int(1/h)+1,N):
    u=i*h
    # rho(u) = rho(u-h) - int_{u-h}^{u} rho(t-1)/t dt (trapezoid)
    a=rho[i-1-int(1/h)]/(u-h); b=rho[i-int(1/h)]/u
    rho[i]=rho[i-1]-h*(a+b)/2
for e in [40,50,60,71]:
    u=e*math.log(2)/math.log(97)
    print(f"x=2^{e}: u={u:.3f}, rho(u)={rho[int(round(u/h))]:.3e}")
