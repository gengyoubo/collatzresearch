import json
from math import gcd
d=json.load(open('all.json'))
print("b>1 cycles with zeros on NON-proportional windows:")
for c in d:
    if c['dup'] or c['b']==1: continue
    Z=[w for w in c['W'] if w['zeros'] and not w['prop']]
    if not Z: continue
    print(" m=%d c=%d S=%d K=%d g=%d D=%d b=%d xsign=%d n0=%d"%(c['m'],c['c'],c['S'],c['K'],c['g'],c['D'],c['b'],c['xsign'],c['n0']))
    for w in Z: print("    (%d,%d) Dp=%d gcd(D,Dp)=%d  #Z=%d pos=%s tl=%d alt=%d Dp%%b=%d Dp^2%%b=%d"%(w['p'],w['q'],w['Dp'],w['gcd'],len(w['zeros']),w['zeros'],w['tl'],w['alt'],w['Dp']%c['b'],(w['Dp']**2)%c['b']))
print("\nproportional-window zeros by cycle (b>1):")
for c in d:
    if c['dup']: continue
    Z=[w for w in c['W'] if w['zeros'] and w['prop']]
    if Z: print(" m=%d c=%d S=%d K=%d g=%d b=%d xsign=%d: %s"%(c['m'],c['c'],c['S'],c['K'],c['g'],c['b'],c['xsign'],[(w['p'],w['q'],len(w['zeros']),w['Dp']) for w in Z]))
