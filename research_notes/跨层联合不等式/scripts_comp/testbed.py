import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json,sys
from core import *
bed=[]
for d in list(range(-99,100,2)):
    if d%3==0: continue
    B=3000 if abs(d)>1 else 20000
    for cyc in find_cycles(3,d,B):
        bed.append((3,d,cyc))
for m,d in [(5,1),(5,-1),(7,1),(7,-1),(5,3)]:
    for cyc in find_cycles(m,d,3000,cap=10**12):
        bed.append((m,d,cyc))
rows=[]
for m,d,cyc in bed:
    w=word_of(cyc); q=quantities(w,m,d)
    assert q['xs'][0]==cyc[0], (m,d,cyc[:5])
    q1=quantities(w,3,1) if m==3 else None
    rows.append(dict(m=m,d=d,xmin=cyc[0],S=q['S'],K=q['K'],D=q['D'],w=''.join(map(str,w)),
      G=q['G'],Q=q['Q'],H=q['H'],Q1=q['Q1'],G1=q['G1'],
      H1=(q1['H'] if q1 else None), E1=(q1['E'] if q1 else None),
      xmin1=(str(q1['xmin']) if q1 else None), Lam=q['Lam']))
json.dump(rows,open('testbed.json','w'))
print(len(rows))
from collections import Counter
print(Counter((r['m'],r['d']) for r in rows))
