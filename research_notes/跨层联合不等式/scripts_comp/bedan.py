import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json
from core import *
from fractions import Fraction as F
rows=json.load(open('testbed.json'))
print('m d xmin S K D Q1 xmin/d H1 F1@1 F3@1 sameclasses Q1|d')
bad=0
for r in rows:
    w=[int(ch) for ch in r['w']]; m,d=r['m'],r['d']
    if m!=3:
        q=quantities(w,m,d)
        print('m=%d d=%d xmin=%d S=%d K=%d D=%d G=%d H=%d'%(m,d,r['xmin'],r['S'],r['K'],r['D'],q['G'],q['H'])); continue
    q1=quantities(w,3,1)
    x1=q1['xmin']  # signed
    ok=(d%q1['Q1']==0)
    if not ok: bad+=1
    same=classes(w,3,d)==classes(w,3,1)
    F1=abs(x1)<1; F3=abs(x1)<q1['Q1']
    print(m,d,r['xmin'],r['S'],r['K'],r['D'],q1['Q1'],round(float(abs(x1)),3),q1['H'],F1,F3,same,ok, 'E1/G1=%s'%(F(q1['E'],q1['G1'])) )
print('Q1 not dividing d:',bad)
