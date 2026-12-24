import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json
from core import *
from fractions import Fraction as F
from collections import defaultdict
SMAX=int(sys.argv[1]) if len(sys.argv)>1 else 18
words=[]
for S in range(2,SMAX+1):
    for w in lyndon(S):
        K=sum(w)
        if K==0 or 2**S-3**K<=0: continue
        words.append(w)
print('words',len(words))
stat=defaultdict(int); minQ1=defaultdict(lambda:(10**30,None)); maxxmin=(0,None)
F1fail=[];F3fail=[];F3bfail=[]; Hlt2=[]; R=[]
for w in words:
    q=quantities(w,3,1); s=''.join(map(str,w))
    if q['Q']==1: print('integer cycle word',s); continue
    S=q['S']
    if q['Q1']<minQ1[S][0]: minQ1[S]=(q['Q1'],s)
    if q['xmin']>maxxmin[0]: maxxmin=(q['xmin'],s)
    stat['n']+=1
    if q['xmin']>=1: stat['F1fail']+=1; F1fail.append((s,q['xmin'],q['Q']))
    if q['xmin']>=q['Q']: stat['F3fail']+=1; F3fail.append((s,float(q['xmin']),q['Q']))
    if q['xmin']>=q['Q']**F(1,2) if False else q['xmin']**2>=q['Q']: stat['F3bfail']+=1
    if q['H']<2: Hlt2.append((s,q['H'],q['Q']))
    if q['R2']==q['R3']: stat['R2eqR3']+=1
print(dict(stat))
print('max xmin',float(maxxmin[0]),maxxmin[1])
print('min Q1 by S',{S:v for S,v in sorted(minQ1.items())})
print('F1 fail examples (first 8 by S)',[(s,float(x),Q) for s,x,Q in F1fail[:8]])
print('F3 fail count',len(F3fail),'examples',sorted(F3fail,key=lambda t:len(t[0]))[:10])
print('H<2 nontrivial words:',len(Hlt2),Hlt2[:5])
