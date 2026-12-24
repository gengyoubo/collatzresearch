import sys,os,collections; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from verify import parse, Cw
import glob
R=[]
for K in range(2,7): R+=parse(f'c99_K{K}.txt')
cnt=collections.Counter(); 
for K,c,a,S,x,g,el in R:
    D=(1<<S)-a**K; m=D//c; cnt[(K,'m=1' if m==1 else ('m<=10' if m<=10 else 'm>10'))]+=1
print(sorted(cnt.items()))
# K=2 S even: max a vs c
R2=[r for r in parse('c999_K2.txt')]
ev=[r for r in R2 if r[3]%2==0]
print("K=2 |c|<=999: total",len(R2)," S even:",len(ev)," max a/c^4 over S even:",max(r[2]/abs(r[1])**4 for r in ev))
print(" S even examples with largest a:",sorted(ev,key=lambda r:-r[2])[:5])
# families
def ok(a,c,K,x):
    y=x;
    for j in range(K):
        y=a*y+c; y//= (y&-y)
    return y==x
print("F1 c=2^k+1,a=2^(2k-1)-1,x=2^(k-1)+1:",all(ok(2**(2*k-1)-1,2**k+1,2,2**(k-1)+1) for k in range(2,200)))
print("F2 c=2^k+1,a=2^(2k-2)-2^(k-1)-1,x=1:",all(ok(2**(2*k-2)-2**(k-1)-1,2**k+1,2,1) for k in range(3,200)))
print("F3 c=9,a=2^m-3,x=1,K=3:",all(ok(2**m-3,9,3,1) for m in range(3,300)))
# full-load: m=1 list for K=2
print("K=2 m=1 (c=D) cycles |c|<=99:",sorted({(r[1],r[2],r[3]) for r in parse('c99_K2.txt') if (1<<r[3])-r[2]**2==r[1]}))
# c=+-1 per K summary from cpm1
