from math import gcd, log
best=[]
for p in range(1,61):
  for a in range(0,int(p*log(2)/log(3))+2):
    for q in range(p+1,61):
      for b in range(0,int(q*log(2)/log(3))+2):
        if p*b==q*a: continue
        P1=2**p-3**a;P2=2**q-3**b
        if P1==0 or P2==0: continue
        g=gcd(P1,P2)
        if g>1: best.append((log(g)/log(max(abs(P1),abs(P2))),g,p,a,q,b))
best.sort(reverse=True)
for r in best[:15]: print(r)
import collections
print(len(best))
