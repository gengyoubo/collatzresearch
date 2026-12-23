# F3 (support<=3, |l|<=2) and F2b, F1 for long words at near-convergent (S,K), exact ints.
import bisect, math, random, sys

def cyc(w):
    S=len(w); K=w.count('1'); D=2**S-3**K
    r=0
    for j,ch in enumerate(w):
        if ch=='1': r=3*r+2**j
    c=[r]
    for j in range(S-1):
        nx=3*c[-1]+D if w[j]=='1' else c[-1]
        assert nx%2==0; c.append(nx//2)
    return S,K,D,c

def F3num(c):
    S=len(c); lam=(-2,-1,1,2)
    P={0}
    for u in range(S):
        for a in lam:
            P.add(a*c[u])
            for w in range(u,S):
                for b in lam: P.add(a*c[u]+b*c[w])
    P=sorted(P); best=min(abs(x) for x in P if x)
    for w in range(S):
        for b in lam:
            t=-b*c[w]; i=bisect.bisect_left(P,t); j=i
            while j<len(P) and P[j]==t: j+=1
            if j<len(P): best=min(best,P[j]-t)
            if i>0: best=min(best,t-P[i-1])
    return best
def F2bnum(c):
    best=None
    for u in range(len(c)):
        for v in range(len(c)):
            if u==v: continue
            for e in range(5):
                for g in range(5):
                    d=abs((c[u]<<e)-3**g*c[v])
                    if d and (best is None or d<best): best=d
    return best
def christoffel(S,K):
    return ''.join('1' if ((i+1)*K)//S-(i*K)//S else '0' for i in range(S))
if __name__=='__main__':
    random.seed(7)
    for S,K in [(27,17),(46,29),(65,41),(19,12),(84,53)]:
        D=2**S-3**K; base=christoffel(S,K)
        words=[base]
        for _ in range(40):
            l=list(base)
            for _ in range(random.randint(1,4)):
                i,j=random.sample(range(S),2); l[i],l[j]=l[j],l[i]
            words.append(''.join(l))
        for _ in range(10):
            l=['1']*K+['0']*(S-K); random.shuffle(l); words.append(''.join(l))
        res=[]
        for w in set(words):
            S_,K_,D_,c=cyc(w); G=math.gcd(c[0],abs(D)); b=abs(D)//G
            f3=F3num(c); f2=F2bnum(c)
            res.append((f3/abs(D),f2/abs(D),min(c)/abs(D),b,w))
        res.sort(reverse=True)
        n3=sum(1 for r in res if r[0]>=1); n2=sum(1 for r in res if r[1]>=1)
        print(f"(S,K)=({S},{K}) D={D} sign={'+' if D>0 else '-'} |D|/3^K={abs(D)/3**K:.4f} words={len(res)}  #F3>=1: {n3}  #F2b>=1: {n2}")
        for r in res[:4]:
            print(f"   F3={r[0]:.4g} F2b={r[1]:.4g} xmin={r[2]:.4g} log2b={math.log2(r[3]):.1f} b={'1' if r[3]==1 else '>1'} w={r[4]}")
