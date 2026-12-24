import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cyc import *
from math import log2
data = []
for d in range(-499, 500, 2):
    for c in cycles_by_iteration(3, d, 300, maxsteps=2000):
        if 0 not in c: data.append((3, d, c))
for a in [5, 7, 9, 11, 13, 15, 31, 63]:
    for d, c in cycles_by_vectors(a, 4, 16 if a < 16 else 22): data.append((a, d, c))
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
bad_gap=0; bad_prof=0; bad_sum=0; n_pos=0; mixed=0
for a,d,c in data:
    if min(c)<0<max(c): mixed+=1
    A=sorted(c); N=len(A); A1=[x for x in A if x%2]; K=len(A1)
    # 2-adic profile: #{v2(x)=i} == #{z in A1: v2(a z + d) >= i+1}
    for i in range(0, 40):
        if sum(1 for x in A if v2(x)==i) != sum(1 for z in A1 if v2(a*z+d)>=i+1): bad_prof+=1; break
    if sum(v2(a*z+d) for z in A1)!=N: bad_sum+=1
    if A[0]>0 and d>0:
        n_pos+=1
        for z,z2 in zip(A1,A1[1:]):
            if not z2 <= (a*z+d)//2: bad_gap+=1; break
print(len(data),"mixed",mixed,"profile bad",bad_prof,"sum bad",bad_sum,"pos d>0",n_pos,"odd-gap bad",bad_gap)
k=0
for a,d,c in data:
    A=sorted(c); A1=[x for x in A if x%2]
    if A[0]>0 and d>0:
        for z,z2 in zip(A1,A1[1:]):
            if not z2 < (a*z+d)//2:
                print(a,d,A,z,z2); k+=1; break
    if k>3: break
