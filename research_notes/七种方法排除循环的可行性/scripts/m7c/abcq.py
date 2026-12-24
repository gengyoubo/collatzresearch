import math, sys
from sympy import factorint
def rad(n):
    n=abs(n); r=1
    for p in factorint(n): r*=p
    return r
def cyc(a,c,x0):
    xs=[];x=x0;S=0
    while True:
        xs.append(x); y=a*x+c; u=0
        while y%2==0: y//=2;u+=1
        S+=u; x=y
        if x==x0: break
    return xs,len(xs),S
def C_of(a,xs,c):
    return None
cases=[("3x-1",3,-1,5),("3x-1",3,-1,17),("5x+1",5,1,1),("5x+1",5,1,13),("5x+1",5,1,17),
       ("181x+1",181,1,27),("181x+1",181,1,35),("3x+13",3,13,131),("3x+5",3,5,187),("3x+5",3,5,347),("3x+1 trivial",3,1,1)]
print("name | x0 | K | S | D | x_min | q=log max/log rad(a^K*|D|*2^S) | gcd(D,cC)=|D|?")
for nm,a,c,x0 in cases:
    xs,K,S=cyc(a,c,x0)
    D=2**S-a**K
    big=max(2**S,a**K)
    r=rad(a*D*2) if D!=0 else 0
    q=math.log(big)/math.log(r)
    print(nm,x0,K,S,D,min(xs),round(q,4),sep=" | ")
print("F3 family c=9, a=2^m-3, K=3, S=3m")
for m in range(3,26):
    a=2**m-3; D=2**(3*m)-a**3
    q=math.log(2**(3*m))/math.log(rad(a*D*2))
    print(m,a,D,D//9,round(q,4))
# 3x+1: requirement for a cycle with x_min>=X0=2^71: D <= K*3^(K-1)/X0 roughly (from x_min <= K 3^K/(3D))
print("3x+1: needed lower bound on abc quality (rad<=6D) for a nontrivial cycle with xmin>=2^71")
X0=2**71
L=math.log(3)/math.log(2)
for K in [10,100,306,1000,15601,10**5,10**6,10**8]:
    S=math.ceil(K*L)
    logDmax=math.log(K)+(K-1)*math.log(3)-math.log(X0)
    # actual D for this K
    logD=S*math.log(2)+math.log1p(-math.exp(K*math.log(3)-S*math.log(2)))
    qneed=S*math.log(2)/(math.log(6)+min(logDmax,logD))
    qact=S*math.log(2)/(math.log(6)+logD)
    print(K,S,"log2(Dmax_cycle)=%.1f"%(logDmax/math.log(2)),"log2(D_actual)=%.1f"%(logD/math.log(2)),"q_lb_if_cycle=%.6f"%qneed,"q_lb_actual=%.6f"%qact)
