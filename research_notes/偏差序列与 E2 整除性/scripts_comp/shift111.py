"""Exact closure check: (a) w0=wp=0  =>  x*(w) = 2 x*(w[1:]+[0]);  (b) n1=n2=r, w0=wp=1  =>  x*(w) = (2 x*(v)-1)/3, v=w[1:]+[1].
Hence E2-divisibility is invariant under these shifts (which shift every h_j by the same constant)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
from hlib import BC
random.seed(3)
def xs(w,p,r):
    B,C=BC(w,p,r); return -C/B
ba=bb=na=nb=0
for _ in range(4000):
    p=random.randint(3,14); r=round(p/1.58496)
    w=[random.randint(0,1) for _ in range(2*p)]
    if random.random()<0.5:
        w[0]=w[p]=0; v=w[1:]+[0]; na+=1
        if xs(w,p,r)!=2*xs(v,p,r): ba+=1
    else:
        h1=[1]+random.sample([1]*(r-1)+[0]*(p-r),p-1); h2=[1]+random.sample([1]*(r-1)+[0]*(p-r),p-1)
        w=h1+h2; v=w[1:]+[1]; nb+=1
        if xs(w,p,r)!=(2*xs(v,p,r)-1)/3: bb+=1
print(f"(a) 000-shift identity failures {ba}/{na};  (b) 111-shift (n1=n2=r) failures {bb}/{nb}")
