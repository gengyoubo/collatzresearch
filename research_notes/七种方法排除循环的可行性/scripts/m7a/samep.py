# same prime q, same multiplicative group data, different hit status across (S,K)
import importlib.util,sys
from sympy import factorint
spec=importlib.util.spec_from_file_location("L","local.py")
src=open("local.py").read().split("rows = []")[0]
exec(src)
res={}
for S in range(4,45):
    for K in range(max(2,(S+1)//2),S):
        D=2**S-3**K
        if D<=0: break
        for p,e in factorint(D,limit=10**6).items():
            if p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101) and e==1:
                res.setdefault(p,[]).append((S,K,hit_zero(S,K,p)))
for p,v in sorted(res.items()):
    hs=[x for x in v if x[2]]; ns=[x for x in v if not x[2]]
    if ns: print(p,"NOT hit:",ns[:4]," hit:",hs[:4], "n_hit",len(hs))
print("primes always hit:",[p for p,v in res.items() if all(x[2] for x in v)])
