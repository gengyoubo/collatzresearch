import sys; sys.path.insert(0, r"C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/双尺度零点算术等式/scripts_theory")
from zeros import *
import random
bad=0;tot=0
for p in range(1,6):
  for qq in range(p+1):
    for x,bits in zero_set(p,qq):
        y=x; ws=[]
        for i in range(2*p):
            ws.append(y.numerator%2); y=T(y)
        tot+=1
        if tuple(ws)!=bits: bad+=1
print(tot,bad)
# direct z check
def z_of(x,p,qq):
    xs=[x]
    for i in range(2*p): xs.append(T(xs[-1]))
    par=[v.numerator%2 for v in xs[:2*p]]
    N0=sum(par[:p]);N1=sum(par[p:])
    return xs[0]-2*F(3)**(qq-N0)*xs[p]+F(3)**(2*qq-N0-N1)*xs[2*p]
print([ (x, z_of(x,3,2)) for x,b in zero_set(3,2)[:5]])
