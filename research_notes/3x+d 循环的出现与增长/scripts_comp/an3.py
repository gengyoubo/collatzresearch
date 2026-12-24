import collections, math
cyc=[l.split()[1:] for l in open('all.txt') if l.startswith('C')]
cyc=[(int(d),int(S),int(K),int(mn)) for d,S,K,mn,mx in cyc]
by=collections.defaultdict(list)
for c in cyc: by[c[0]].append(c)
pos=[a for a in range(1,2002,2) if a%3]; 
print("positive d with no cycle:",[d for d in pos if not by[d]])
neg=[-a for a in pos]
have=[d for d in neg if by[d]]
print("negative d with >=1 cycle: %d/%d"%(len(have),len(neg)))
for lo,hi in [(1,250),(250,500),(500,1000),(1000,2002)]:
    sub=[d for d in neg if lo<=-d<hi]; print("  |d| in [%d,%d): frac with cycle %.3f"%(lo,hi,sum(1 for d in sub if by[d])/len(sub)))
# S_max(d) growth
print("positive d: S_max/d by range, and mean #cycles")
for lo,hi in [(1,250),(250,500),(500,1000),(1000,2002)]:
    sub=[d for d in pos if lo<=d<hi]
    r=[max(c[1] for c in by[d])/d for d in sub]
    print("  [%d,%d): median S_max/d=%.3f max=%.3f  mean S_max=%.1f mean #cyc=%.2f  median xmin/d=%.3f"%(lo,hi,sorted(r)[len(r)//2],max(r),sum(max(c[1] for c in by[d]) for d in sub)/len(sub),sum(len(by[d]) for d in sub)/len(sub), sorted(c[3]/d for d in sub for c in by[d])[len([1 for d in sub for c in by[d]])//2]))
# K/S distribution
for sgn,name in ((1,"pos"),(-1,"neg")):
    ks=[c[2]/c[1] for c in cyc if c[0]*sgn>0 and abs(c[0])>1]
    hist=collections.Counter(round(k,2)//0.05*0.05 for k in ks)
    print(name,"K/S histogram:",sorted((round(a,2),b) for a,b in hist.items()))
# first appearance of each (S,K) class: smallest |d| (positive side) vs |D|
first={}
for d,S,K,mn in cyc:
    key=(S,K)
    if key not in first or abs(d)<abs(first[key]): first[key]=d
rat=[]
for (S,K),d in first.items():
    D=2**S-3**K; rat.append((abs(D)//abs(d),S,K,d))
print("classes:",len(first),"; first-appearance d == |D| (m=1):",sum(1 for r in rat if r[0]==1))
# mean log(x_min/d) vs K/S
import statistics
for lo in [0.40,0.45,0.50,0.55,0.60,0.62,0.63]:
    v=[math.log10(c[3]/abs(c[0])) for c in cyc if lo<=c[2]/c[1]<lo+0.05 and c[0]>0]
    if v: print("pos K/S in [%.2f,%.2f): n=%d median log10(xmin/d)=%.2f"%(lo,lo+0.05,len(v),statistics.median(v)))
