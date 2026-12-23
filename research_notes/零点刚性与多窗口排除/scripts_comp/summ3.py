import json
d=json.load(open('all.json'))
print("b=1 cycles: windows with tl&alt (hypotheses) but neither Z nor small:")
for c in d:
    if c['dup'] or c['b']!=1 or c['S']<2: continue
    bad=[(w['p'],w['q'],w['partner']) for w in c['W'] if w['tl'] and w['alt'] and not w['zeros'] and not w['small']]
    good=[(w['p'],w['q'],w['partner']) for w in c['W'] if w['tl'] and w['alt'] and (w['zeros'] or w['small'])]
    print(" m=%d c=%d S=%d K=%d xsign=%d  tl&alt windows: either-or OK %s ; FAIL %s"%(c['m'],c['c'],c['S'],c['K'],c['xsign'],good,bad))
