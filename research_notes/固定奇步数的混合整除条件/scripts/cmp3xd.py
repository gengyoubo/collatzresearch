import csv,sys,collections
prev={int(r['d']):int(r['min']) for r in csv.DictReader(open(sys.argv[1],encoding='utf-8'))}
ours=collections.defaultdict(list)   # c -> list of (K,xmin,S)
for K in range(1,9):
    for line in open(f'a3_K{K}.txt'):
        f=line.split(); ours[int(f[1])].append((int(f[0]),int(f[4]),int(f[3])))
bad=0; eq=0; tot=0
for d in range(1,1001):
    if d in ours:
        m=min(x for K,x,S in ours[d]); tot+=1
        if prev[d]>m: bad+=1; print("CONFLICT",d,prev[d],m)
        if prev[d]==m: eq+=1
print("d in 1..1000 with K<=8 primitive cycle:",tot," prev_min==our_min:",eq," conflicts:",bad)
# d with min cycle found earlier but none with K<=8
pos=[d for d in range(1,1001,2) if d%3 and d not in ours]
print("positive d (odd, 3 not | d) <=1000 with NO primitive cycle with K<=8:",len(pos), pos[:40])
for s in (1,-1):
  for K in range(1,9):
    cs=sorted({c for c in ours if s*c>0 and any(k==K for k,_,_ in ours[c])},key=abs)
    print(("c>0" if s>0 else "c<0"),"K=",K,"#c=",len(cs),"c:",cs[:60])
