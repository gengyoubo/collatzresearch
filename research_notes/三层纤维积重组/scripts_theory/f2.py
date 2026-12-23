import sys, math
from math import gcd, comb, log
def lyndon(n):
    w=[-1]
    while w:
        w[-1]+=1
        m=len(w)
        if m==n: yield tuple(w)
        while len(w)<n: w.append(w[len(w)-m])
        while w and w[-1]==1: w.pop()
def cD(w,m=3):
    S=len(w);K=sum(w)
    ones=[s for s,b in enumerate(w) if b]
    return sum(m**(K-1-j)*2**s for j,s in enumerate(ones)),2**S-m**K
def phi(n):
    r=n;p=2;x=n
    while p*p<=x:
        if x%p==0:
            while x%p==0:x//=p
            r-=r//p
        p+=1
    if x>1:r-=r//x
    return r
SMAX=int(sys.argv[1])
Q=[5,7,11,13,17,19,23,25,29,31,35,37,41,43,47]
obs={q:0 for q in Q+[-q for q in Q]+[1,-1]}; exp={q:0.0 for q in obs}
for S in range(1,SMAX+1):
    for w in lyndon(S):
        if sum(w)==0: continue
        c,D=cD(w); G=gcd(c,abs(D)); qs=D//G
        if qs in obs: obs[qs]+=1
        for q in obs:
            if (q>0)==(D>0) and abs(D)%abs(q)==0: exp[q]+=phi(abs(q))/abs(D)
print("S<=",SMAX)
for q in sorted(obs,key=lambda q:(abs(q),q)): print(q,obs[q],"%.2f"%exp[q])
# tail heuristic for q=1, D>0: sum over S>SMAX of sum_K comb(S,K)/S /D
t=0.0
for S in range(SMAX+1,400):
    for K in range(1,S):
        D=2**S-3**K
        if D<=0: break
        t+=comb(S,K)/S/D
print("heuristic tail sum S>%d .. 400: %.4g"%(SMAX,t))
# multiplier layer: same word, m=3 vs m=5
for name,w in [("5x+1 cycle {1,3,8,4,2}",(1,1,0,0,0)),("5x+1 cycle {13,...}",None)]:
    if w is None: continue
    for m in (3,5):
        c,D=(lambda r:r)(cD(w,m)); G=gcd(c,abs(D)); print(name,"m=",m,"c,D=",c,D,"q_s=",D//G, "x0=",c/D)
# -17 cycle word in 3x+1 sign convention: 3x-1 cycle 17,25,37,55,82,41,61,91,136,68,34
