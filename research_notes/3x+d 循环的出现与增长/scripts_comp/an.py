import math,collections,sys
cyc=[tuple(map(float,l.split()[1:])) for l in open('all.txt') if l.startswith('C')]
cyc=[(int(d),int(S),int(K),int(mn),mx) for d,S,K,mn,mx in cyc]
by=collections.defaultdict(list)
for c in cyc: by[c[0]].append(c)
ds=[s*a for a in range(1,2002,2) if a%3 for s in (1,-1)]
print("d values",len(ds),"cycles",len(cyc))
zero=[d for d in ds if not by[d]]
print("d with no primitive cycle:",len(zero),zero[:60])
for sgn in (1,-1):
  sub=[d for d in ds if d*sgn>0]
  cnt=[len(by[d]) for d in sub]
  print("sign",sgn,"mean #cycles",sum(cnt)/len(cnt),"max",max(cnt),[d for d in sub if len(by[d])==max(cnt)])
# records of count
print("count records:")
best=0
for a in range(1,2002,2):
  if a%3==0: continue
  for d in (a,-a):
    n=len(by[d])
    if n>best: best=n; print(" d=%d n=%d"%(d,n))
# S, K, ratio
print("max S per d records:")
best=0
for a in range(1,2002,2):
  if a%3: 
    for d in (a,-a):
      for c in by[d]:
        if c[1]>best: best=c[1]; print(" d=%d S=%d K=%d xmin=%d xmin/|d|=%.2f K/S=%.4f"%(d,c[1],c[2],c[3],c[3]/abs(d),c[2]/c[1]))
print("max xmin/|d| records:")
best=0
for a in range(1,2002,2):
  if a%3:
    for d in (a,-a):
      for c in by[d]:
        r=c[3]/abs(d)
        if r>best: best=r; print(" d=%d S=%d K=%d xmin=%d ratio=%.2f"%(d,c[1],c[2],c[3],r))
