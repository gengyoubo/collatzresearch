import sys; sys.path.insert(0, r"C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/双尺度零点算术等式/scripts_theory")
from zeros import *
from math import gcd
from collections import Counter
P=int(sys.argv[1])
tot_int={}
for p in range(1,P+1):
    row=[]
    for qq in range(p+1):
        zs=zero_set(p,qq)
        ints=[x for x,b in zs if x.denominator==1]
        pos=[x for x in ints if x>0]
        dens=Counter(x.denominator for x,b in zs) if False else None
        Pp=2**p-3**qq
        # max |x|
        mx=max(abs(x) for x,b in zs)
        row.append((qq,Pp,len(ints),len(pos),float(mx)))
        tot_int[(p,qq)]=set(ints)
    print(p,row)
# integer x in [-N,N]: how many (p,q') zero scales
