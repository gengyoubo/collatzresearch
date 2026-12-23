import json
d=json.load(open('all.json'))
print("== all distinct x-unit integer cycles (b=1), S>=2 ==")
for c in d:
    if c['dup'] or c['b']!=1 or c['S']<2: continue
    W=c['W']
    nz=[w for w in W if w['zeros']]
    print("\nm=%d c=%d S=%d K=%d D=%d xsign=%d ns=%s  windows=%d withzeros=%d"%(c['m'],c['c'],c['S'],c['K'],c['D'],c['xsign'],c['ns'][:12],len(W),len(nz)))
    if c['S']<=11:
        for w in W:
            print("   (%d,%d) Dp=%d gcd=%d prop=%d par=%d tl=%d alt=%d Z=%s small=%d signs=%s"%(w['p'],w['q'],w['Dp'],w['gcd'],w['prop'],w['partner'],w['tl'],w['alt'],w['zeros'],w['small'],w['signs']))
