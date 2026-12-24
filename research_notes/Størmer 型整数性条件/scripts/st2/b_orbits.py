import math, random, sys
from sympy import factorint
random.seed(1)
def oddnext(x,d=1):
    y=3*x+d; u=(y & -y).bit_length()-1
    return y>>u, u
def Pplus(n):
    f=factorint(n); return max(f) if f else 1, math.prod(f)
# (C) 3x+1 orbit segments
for e in [40,50,60]:
    els=[]; pairs=[]
    for t in range(60):
        x=random.getrandbits(e)|(1<<(e-1))|1
        seq=[]
        while x>2**(e-12):
            if x%3: seq.append(x)
            x,_=oddnext(x)
        info=[(s,)+Pplus(s) for s in seq]
        els+=info
        pairs+=list(zip(info,info[1:]))
    ratio=[math.log(p)/math.log(s) for s,p,r in els]
    sm={P:sum(p<=P for s,p,r in els) for P in [97,10**3,10**4,10**5]}
    mx=min(max(a[1],b[1]) for a,b in pairs)
    rr=min(math.log(a[2]*b[2])/math.log(a[0]) for a,b in pairs)
    rad1=min(math.log(a[2])/math.log(a[0]) for a in els)
    print(f"2^{e}: elems={len(els)} mean logP+/logx={sum(ratio)/len(ratio):.3f} smooth counts={sm} "
          f"min_pairs max(P+_j,P+_j+1)={mx} min log rad(x_j x_j+1)/log x_j={rr:.3f} min log rad(x)/log x={rad1:.3f}",flush=True)
# (B) 3x+d cycles
tot=0; smooth=0; adj=0; ncyc=0; adjpairs=0; adjS=0
for d in range(1,2002,2):
    if d%3==0: continue
    seen={}; cycles=set()
    for x0 in range(1,4*d+200,2):
        x=x0; path=[]
        for _ in range(3000):
            if x in seen: break
            seen[x]=1; path.append(x); x,_=oddnext(x,d)
        # detect cycle containing x
        y=x; cyc=[]
        for _ in range(5000):
            cyc.append(y); y,_=oddnext(y,d)
            if y==x: break
        else: continue
        if math.gcd(min(cyc),d)!=1: continue
        cycles.add(tuple(sorted(cyc)) and (min(cyc),))
    for (m,) in cycles:
        cyc=[m]; y,_=oddnext(m,d)
        while y!=m: cyc.append(y); y,_=oddnext(y,d)
        ncyc+=1
        S=[max(factorint(c),default=1)<=97 for c in cyc]
        tot+=len(cyc); smooth+=sum(S)
        K=len(cyc)
        adjpairs+=K; adjS+=sum(S[i] and S[(i+1)%K] for i in range(K))
print(f"3x+d (d<=2001, gcd(x,d)=1): cycles={ncyc} odd elems={tot} 97-smooth={smooth} ({smooth/tot:.3f}) adjacent both-smooth pairs={adjS}/{adjpairs}")
