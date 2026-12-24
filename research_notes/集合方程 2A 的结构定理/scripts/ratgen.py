# Rational-analog cycles: each primitive parity word w gives an integer positive cycle of T_{a,d}
# with d = 2^S - a^K (divided by gcd). Output same format as cycall: C a d S K elems(rotated to min)
import random, sys
from math import gcd
def cycle_from_word(a, w):
    S=len(w); K=sum(w); D=2**S - a**K
    # x0 * (2^S - a^K) = d * sum_{i: w_i=1} a^{#ones after i} 2^i ; take d = D => x0 = that sum
    x=0; ones_after=K
    for i,b in enumerate(w):
        if b: ones_after-=1; x += a**ones_after * 2**i
    d=D
    if d<0: pass
    xs=[]; y=x
    for i in range(S):
        xs.append(y); assert y%2==w[i]
        y = (a*y+d)//2 if y&1 else y//2
    assert y==x
    g=0
    for v in xs: g=gcd(g,v)
    g=gcd(g,d)
    xs=[v//g for v in xs]; d//=g
    # here elements positive; d may be negative (b=-1)
    m=min(range(S),key=lambda i:xs[i]); xs=xs[m:]+xs[:m]
    return d, xs
def primitive(w):
    S=len(w)
    for p in range(1,S):
        if S%p==0 and w==w[p:]+w[:p]: return False
    return True
if __name__=="__main__":
    seed=int(sys.argv[1]); N=int(sys.argv[2]); mode=sys.argv[3]  # mode: crit | any
    alist=[int(t) for t in sys.argv[4].split(',')]
    random.seed(seed)
    import math
    cnt=0
    while cnt<N:
        a=random.choice(alist); S=random.randint(2,60)
        if mode=='crit':
            r=math.log(2)/math.log(a); K=max(1,min(S-1,round(S*r+random.choice([-1,0,0,1]))))
        else:
            K=random.randint(1,S)
        if K==S and S>1: continue
        pos=random.sample(range(S),K); w=[0]*S
        for p in pos: w[p]=1
        if not primitive(w): continue
        d,xs=cycle_from_word(a,w)
        print("C",a,d,S,K," ".join(map(str,xs))); cnt+=1
