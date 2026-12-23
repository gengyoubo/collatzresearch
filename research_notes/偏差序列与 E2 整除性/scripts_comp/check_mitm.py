import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
from hlib import BC
from mitm import run
tot=0
for p in range(1,7):
    for r in range(0,p+2):
        if 2**p==3**r or (2**p-3**r)%3==0: continue
        P,B,res=run(p,r)
        S1=set(tuple(w) for w in res)
        S2=set()
        for w in itertools.product([0,1],repeat=2*p):
            Bb,C=BC(list(w),p,r)
            x=-C/Bb; d=x.denominator
            while d%3==0: d//=3
            if d==1: S2.add(w)
        assert S1==S2,(p,r,len(S1),len(S2))
        tot+=1
print("mitm == brute for",tot,"(p,r) pairs, p<=6")
