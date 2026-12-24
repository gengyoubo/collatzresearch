import math
from sympy import primerange
ps=list(primerange(5,98))
def ht(lx):  # Hildebrand-Tenenbaum saddle point for {5..97}-smooth count <= e^lx
    f=lambda a: sum(math.log(p)/(p**a-1) for p in ps)
    lo,hi=1e-6,1.0
    for _ in range(200):
        m=(lo+hi)/2
        if f(m)>lx: lo=m
        else: hi=m
    a=(lo+hi)/2
    phi2=sum(math.log(p)**2*p**a/(p**a-1)**2 for p in ps)
    logzeta=-sum(math.log(1-p**-a) for p in ps)
    return a*lx+logzeta-math.log(a*math.sqrt(2*math.pi*phi2)), a
for e in [40,50,60,71]:
    l1,a=ht((e+1)*math.log(2)); l0,_=ht(e*math.log(2))
    c=math.exp(l1)-math.exp(l0)
    print(f"2^{e}: alpha={a:.3f} HT count in [2^{e},2^{e+1}] ~ {c:.3e}, density among coprime-to-6 ~ {c/(2**e/3):.2e}")
h=1e-4; N=int(12/h)+1; rho=[1.0]*N; s=int(1/h)
for i in range(s+1,N):
    u=i*h; rho[i]=rho[i-1]-h*(rho[i-1-s]/(u-h)+rho[i-s]/u)/2
for e in [40,50,60,71]:
    u=e*math.log(2)/math.log(97); print(f"2^{e}: u={u:.3f} rho={rho[int(round(u/h))]:.3e}")
