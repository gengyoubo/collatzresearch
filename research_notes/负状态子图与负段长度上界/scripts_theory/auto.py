# (A,I) automaton: transitions, negative subgraph, cycles, entropy
from itertools import product
from fractions import Fraction as F
import sys
L=(1,-2,1)
states=[a for a in product((1,3),repeat=3) if min(a)==1]
def trans(a,v):
    raw=[x*3**(1-b) for x,b in zip(a,v)]
    d=min(raw); b=tuple(x//d for x in raw)
    if max(b)>3: return None
    J=sum(c*x*u for c,x,u in zip(L,a,v))
    return b,d,J
T=[]
for a in states:
    for v in product((0,1),repeat=3):
        r=trans(a,v)
        if r: T.append((a,v)+r)
print('transitions',len(T))
for a in states:
    print(a,'sigma_A=',sum(c*x for c,x in zip(L,a)),[(''.join(map(str,v)),b,d,J) for (aa,v,b,d,J) in T if aa==a])
# graph on (A,I,e) with e = track residues mod 3 (in {1,2})
M=int(sys.argv[1]) if len(sys.argv)>1 else 60
def succ(node,use3=True):
    a,I,e=node
    for (aa,v,b,d,J) in T:
        if aa!=a: continue
        if (I-(v[0]+v[2]))%2: continue           # parity I = v0+v2 mod 2
        if use3 and (I-sum(c*x*y for c,x,y in zip(L,a,e)))%3: continue
        num=3*I+J
        if num%(2*d): continue
        I2=num//(2*d)
        e2=tuple(2 if u else (-y)%3 for u,y in zip(v,e))
        yield (b,I2,e2),v
nodes=[(a,I,e) for a in states for I in range(-M,0) for e in product((1,2),repeat=3)]
nodeset=set(nodes)
adj={n:[m for m,v in succ(n) if m in nodeset] for n in nodes}
# prune to nodes lying on infinite paths (iteratively remove sinks)
alive=set(nodes)
changed=True
while changed:
    changed=False
    for n in list(alive):
        if not any(m in alive for m in adj[n]):
            alive.remove(n); changed=True
print('M=',M,'negative nodes',len(nodes),'nodes on infinite negative paths',len(alive))
# spectral radius estimate via power iteration on counts
import math
cnt={n:1.0 for n in alive}
rates=[]
for it in range(200):
    new={n:sum(cnt[m] for m in adj[n] if m in alive) for n in alive}
    s=sum(new.values()); 
    rates.append(s/sum(cnt.values()))
    cnt={n:new[n]/s for n in alive}
print('growth rate of #negative paths (last)',rates[-1])
# find short simple cycles via DFS from each node (length<=8), report distinct I-cycles
cyc=set()
def dfs(start,n,path,depth):
    if depth>8: return
    for m in adj[n]:
        if m not in alive: continue
        if m==start: cyc.add(tuple(path)); continue
        if m in path or m<start: continue
        dfs(start,m,path+[m],depth+1)
for n in sorted(alive):
    dfs(n,n,[n],1)
small=sorted(cyc,key=lambda c:(len(c),[x[1] for x in c]))
seen=set()
for c in small:
    key=(tuple(x[0] for x in c),tuple(x[1] for x in c))
    if key in seen: continue
    seen.add(key)
    if len(seen)<=25: print(len(c),[(x[0],x[1]) for x in c])
print('distinct (A,I) cycles len<=8:',len(seen))
