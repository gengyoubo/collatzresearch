import math
from sympy import factorint
def nx(x,d):
    y=3*x+d; return y>>((y&-y).bit_length()-1)
ncyc=tot=sm=adj=0; big=0
for d in range(1,2002,2):
    if d%3==0: continue
    done=set(); mins=set()
    for x0 in range(1,2*d+400,2):
        x=x0; path={}
        while x not in done and x not in path and x<10**15:
            path[x]=1; x=nx(x,d)
        if x in path:  # new cycle
            c=[x]; y=nx(x,d)
            while y!=x: c.append(y); y=nx(y,d)
            if math.gcd(min(c),d)==1: mins.add(min(c))
        done|=path.keys()
    for m in mins:
        c=[m]; y=nx(m,d)
        while y!=m: c.append(y); y=nx(y,d)
        S=[max(factorint(v),default=1)<=97 for v in c]; K=len(c)
        ncyc+=1; tot+=K; sm+=sum(S); adj+=sum(S[i] and S[(i+1)%K] for i in range(K)); big=max(big,max(c))
print(f"cycles={ncyc} odd elems={tot} 97-smooth={sm} ({sm/tot:.3f}) adjacent both-smooth={adj} ({adj/tot:.3f}) max element={big}")
