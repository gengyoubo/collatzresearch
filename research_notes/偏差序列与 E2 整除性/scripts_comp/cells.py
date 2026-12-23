import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle
from math import comb, sqrt
from collections import Counter
from xlist import fate
p,r=19,12
_,_,P,B,res,xs=pickle.load(open('div_19_12.pkl','rb'))
obs=Counter((sum(w[:p]),sum(w[p:])) for w in res)
rows=[]
for n1 in range(p+1):
    for n2 in range(p+1):
        e=comb(p,n1)*comb(p,n2)/B
        if e>=5: rows.append(((obs[(n1,n2)]-e)/sqrt(e),n1,n2,obs[(n1,n2)],round(e,1)))
rows.sort()
print("most negative:",rows[:6]); print("most positive:",rows[-6:])
# marginal in n1-n2
d=Counter(); e=Counter()
for n1 in range(p+1):
    for n2 in range(p+1):
        d[n2-n1]+=obs[(n1,n2)]; e[n2-n1]+=comb(p,n1)*comb(p,n2)/B
print("n2-n1: obs/exp", [(k,d[k],round(e[k],1)) for k in range(-6,7)])
d=Counter(); e=Counter()
for n1 in range(p+1):
    for n2 in range(p+1):
        d[n1+n2]+=obs[(n1,n2)]; e[n1+n2]+=comb(p,n1)*comb(p,n2)/B
print("n12: obs/exp", [(k,d[k],round(e[k],1)) for k in range(10,30)])
# sign vs n12
sg=Counter()
for w,x in zip(res,xs): sg[(sum(w)>=19, x>0)]+=1
print("(n12>=p, x>0):",dict(sg))
