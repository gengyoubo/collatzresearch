import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from christoffel import ordP, swaps, wins
from hlib import all_mechanical, LOG23
for p,r in wins:
    bad=0; tot=0
    for w in all_mechanical(2*p,LOG23):
        for v in [w]+swaps(w):
            if ordP(v,p,r)>=1:
                tot+=1
                if not (v[:p]==v[p:] and sum(v[:p])==r): bad+=1
    print(p,r,"ord>=1 words:",tot,"not of form uu with N(u)=r:",bad)
