import csv,collections,sys
from math import gcd
rows=list(csv.DictReader(open('mw_table.csv')))
by=collections.defaultdict(list)
for r in rows:
    by[(int(r['a']),int(r['b']))].append((int(r['aW']),int(r['M']),int(r['Ich']),int(r['count'])))
print("a b | M: min aW (=> min W)   | maxM | intbound-minaW(M)")
for (a,b),L in sorted(by.items()):
    mins=collections.defaultdict(lambda:10**9); maxM=0
    for aW,M,I,c in L:
        mins[M]=min(mins[M],aW); maxM=max(maxM,M)
    s=" ".join(f"{M}:{mins[M]}" for M in sorted(mins))
    # integer-cycle bound gives min aW >= 3a-b+M-1 (first regime)
    s2=" ".join(f"{M}:{3*a-b+M-1}" for M in sorted(mins))
    print(a,b,"|",s,"| maxM",maxM,"| int:",s2)
# relation M vs Ich
tot=collections.Counter()
for (a,b),L in by.items():
    for aW,M,I,c in L: tot[(M,I)]+=c
print("joint (M,Ich) counts over all a<=10:")
Ms=sorted({m for m,i in tot}); Is=sorted({i for m,i in tot})
print("M\\I",Is)
for m in Ms: print(m,[tot[(m,i)] for i in Is])
# mean M vs W bins for a=9,10 big classes
for key in [(9,4),(9,5),(10,3),(10,7)]:
    L=by[key]; a=key[0]
    d=collections.defaultdict(lambda:[0,0,0])
    for aW,M,I,c in L:
        k=aW//a  # floor W
        d[aW][0]+=c; d[aW][1]+=M*c
    print(key,"aW: meanM (count) for selected aW")
    print(" ".join(f"{w}:{d[w][1]/d[w][0]:.2f}({d[w][0]})" for w in sorted(d) if w%3==0))
