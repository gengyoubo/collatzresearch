import json,sys
from collections import Counter
d=json.load(open('all.json'))
print("cycles",len(d),"distinct x-cycles",sum(1 for c in d if not c['dup']))
viol=0; zp=0; cnt=Counter()
for c in d:
    for W in c['W']:
        if W['zeros']:
            zp+=1
            if not W['bdivDp2']: viol+=1
            cnt[(c['b']==1, W['gcd']==1, W['prop'])]+=1
print("window-pairs with zeros",zp," violating b|Dp^2:",viol)
for k,v in sorted(cnt.items()): print(" b==1:%s gcd==1:%s prop:%s -> %d"%(k+(v,)))
print("\n== cycles with zeros on some gcd(D,Dp)=1 non-proportional window (distinct x-cycles) ==")
for c in d:
    if c['dup']: continue
    Z=[W for W in c['W'] if W['zeros'] and W['gcd']==1 and not W['prop']]
    if not Z: continue
    nz=[W for W in c['W'] if not W['prop'] and W['gcd']==1]
    print("m=%d c=%d S=%d K=%d g=%d D=%d b=%d xsign=%d n0=%d ns=%s"%(c['m'],c['c'],c['S'],c['K'],c['g'],c['D'],c['b'],c['xsign'],c['n0'],c['ns'][:12]))
    print("   #gcd1-nonprop windows=%d, with zeros=%d"%(len(nz),len(Z)))
    for W in Z[:40]: print("     (p,q)=(%d,%d) Dp=%d zeros=%s partner=%s tl=%s alt=%s signs=%s"%(W['p'],W['q'],W['Dp'],W['zeros'],W['partner'],W['tl'],W['alt'],W['signs']))
