import json
from collections import defaultdict
d=json.load(open('all.json'))
for c in d:
    if c['dup']: continue
    S,K=c['S'],c['K']
    Z={(w['p'],w['q']):w for w in c['W'] if w['zeros'] and not w['prop']}
    if not Z: continue
    cls={}
    for (p,q) in Z:
        k=min((p,q),(S-p,K-q)); cls.setdefault(k,[]).append((p,q))
    # complement check
    ok=all(set(Z[(S-p,K-q)]['zeros'])==set((t+2*p)%S for t in Z[(p,q)]['zeros']) for (p,q) in Z if (S-p,K-q) in Z)
    allcomp=all((S-p,K-q) in Z for (p,q) in Z)
    pos=defaultdict(set)
    for k,ws in cls.items():
        for wd in ws:
            for t in Z[wd]['zeros']: pos[t].add(k)
    shared={t:sorted(v) for t,v in pos.items() if len(v)>1}
    print("m=%d c=%d S=%d K=%d b=%d xsign=%d : %d classes %s ; complement-closed=%s shift2p-ok=%s ; positions shared by >=2 classes: %s"%(c['m'],c['c'],S,K,c['b'],c['xsign'],len(cls),sorted(cls.values()),allcomp,ok,shared))
