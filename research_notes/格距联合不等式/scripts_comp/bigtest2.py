import math, random, time, sys
exec(open('bigtest.py').read().split("if __name__")[0])
random.seed(3)
for S,K in [(485,306),(84,53),(65,41)]:
    D=2**S-3**K; base=christoffel(S,K)
    ws=[base]
    for _ in range(3):
        l=list(base); i,j=random.sample(range(S),2); l[i],l[j]=l[j],l[i]; ws.append(''.join(l))
    for w in ws:
        t=time.time(); S_,K_,D_,c=cyc(w); G=math.gcd(c[0],abs(D)); b=abs(D)//G
        f3=F3num(c)
        print(f"(S,K)=({S},{K}) sign={'+' if D>0 else '-'} |D|/3^K={abs(D)/3**K:.5f} F3={f3/abs(D):.5g} xmin={min(c)/abs(D):.5g} xmax={max(c)/abs(D):.5g} log2b={math.log2(b):.1f} christoffel={w==base} t={time.time()-t:.1f}s",flush=True)
