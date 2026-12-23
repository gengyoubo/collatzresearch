import sys; sys.path.insert(0, r"C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/双尺度零点算术等式/scripts_theory")
from zeros import *
from math import log
from collections import Counter
P=int(sys.argv[1]); wt=sys.argv[2]=='w'
sets={}
for p in range(1,P+1):
    for qq in (range(p+1) if wt else [None]):
        sets[(p,qq)]={x:b for x,b in zero_set(p,qq,wt)}
def per(x,maxit=5000):
    seen={};y=x;i=0
    while y not in seen and i<maxit:
        seen[y]=i;y=T(y);i+=1
    return (seen[y], i-seen[y]) if y in seen else None
keys=sorted(sets); out=[]
for i,k1 in enumerate(keys):
    for k2 in keys[i+1:]:
        if k1[0]==k2[0]: continue
        for x in set(sets[k1])&set(sets[k2]):
            out.append((k1,k2,x))
print("pairs",len(out),"distinct",len(set(o[2] for o in out)))
# classify
cl=Counter()
for k1,k2,x in out:
    mu_per=per(x)
    oncyc = mu_per is not None and mu_per[0]==0
    trivial = oncyc and mu_per[1] and k1[0]%mu_per[1]==0 and k2[0]%mu_per[1]==0
    cl[(x.denominator==1, x>0, 'trivial' if trivial else ('cycle' if oncyc else 'noncycle'))]+=1
for k,v in sorted(cl.items(),key=str): print(k,v)
if wt:
  # rounded regime
  print("rounded-q' pairs (q'=round(p*log2/log3)), both p,q>=2:")
  for k1,k2,x in out:
    if k1[0]>=2 and k1[1]==round(k1[0]*log(2)/log(3)) and k2[1]==round(k2[0]*log(2)/log(3)):
      print(k1,k2,x,per(x), ''.join(map(str,sets[k2][x])))
