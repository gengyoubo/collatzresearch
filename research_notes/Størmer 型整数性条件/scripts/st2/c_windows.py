import sys
from sympy import primerange
def gen(B, ps):
    lim=1<<B; out=[]
    def rec(v,i):
        if i==len(ps): out.append(v); return
        while v<=lim:
            rec(v,i+1); v*=ps[i]
    rec(1,0); return out
for P,B in [(7,200),(11,160),(13,140),(17,120),(19,110),(23,100),(29,90)]:
    ps=list(primerange(5,P+1))
    xs=gen(B,ps)
    def sm(n):
        for p in ps:
            while n%p==0: n//=p
        return n==1
    best={1:[],2:[],3:[]}; maxu=(0,0)
    for x in xs:
        if x==1: continue
        y=x; 
        for k in (1,2,3):
            z=3*y+1; u=(z&-z).bit_length()-1; y=z>>u
            if k==1 and u>maxu[0]: maxu=(u,x)
            if sm(y): best[k].append(x)
    s=f"P={P} B={B} #smooth odd non-3 x={len(xs)} max v2(3x+1)={maxu[0]} (x={maxu[1]})"
    for k in (1,2,3):
        b=sorted(best[k])
        s+=f" | k={k}: #sol={len(b)}, largest x={b[-1] if b else None} (~2^{b[-1].bit_length() if b else 0})"
    print(s,flush=True)
