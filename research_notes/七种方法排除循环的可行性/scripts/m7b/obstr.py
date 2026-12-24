import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from val import factor
from math import gcd
# obstruction cycles: map ax+c, start x (odd). compute word, D, C, valuations
def cyc(a,c,x0):
    xs=[];us=[];x=x0
    while True:
        xs.append(x); y=a*x+c; u=0
        while y%2==0: y//=2; u+=1
        us.append(u); x=y
        if x==x0: break
        if len(xs)>500: return None
    K=len(xs); S=sum(us)
    s=[0]
    for u in us[:-1]: s.append(s[-1]+u)
    C=sum(a**(K-1-i)*(1<<s[i]) for i in range(K))
    D=(1<<S)-a**K
    return xs,us,K,S,D,C

cases=[(3,-1,5),(3,-1,17),(5,1,1),(5,1,13),(5,1,17),(181,1,27),(181,1,35),(3,13,131),(3,5,187),(3,5,347),(13,9,1),(61,9,1)]
for a,c,x0 in cases:
    r=cyc(a,c,x0)
    xs,us,K,S,D,C=r
    f=factor(D); g=gcd(abs(D),C)
    vals={p:(f[p], next(e for e in range(0,99) if C%(p**(e+1))!=0)) for p in f}
    print(f"{a}x{c:+d} x0={x0} K={K} S={S} u={us} D={D} fac={dict(f)} (v_p(D),v_p(C))={vals} c(w)={abs(D)//g} check c*C/D={c*C/D}")
    if K<=12: print('   elems',xs)
