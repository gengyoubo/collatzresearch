import itertools
from math import gcd
from collections import defaultdict
def cnum(w):
    K=sum(w);N=0;c=0
    for t,b in enumerate(w):
        if b: c+=2**t*3**(K-1-N); N+=1
    return c
for (a,b,m) in [(8,5,2),(5,3,3),(7,4,2),(8,5,3)]:
    S,K=m*a,m*b;P=2**a-3**b;D=2**S-3**K;Q3=D//P
    grp=defaultdict(set);nP=0;nQ=0;tot=0
    it=itertools.combinations(range(S),K)
    for bits in it:
        w=[0]*S
        for p in bits:w[p]=1
        c=cnum(w);ph=[];N=0
        for t in range(S):
            if w[t]: ph.append(b*t-a*N);N+=1
        key=tuple(sorted(ph));grp[key].add(c%P)
        nP+=c%P==0;nQ+=c%Q3==0;tot+=1
        if (a,b,m)==(8,5,3) and tot>=400000: break
    viol=sum(1 for s in grp.values() if len(s)>1)
    # folded: phi mod a with weight 3^{j}
    print((a,b,m),'words',tot,'height-multiset classes',len(grp),'classes with >1 value of c mod P:',viol,'P|c frac',nP/tot,'1/P',1/P,'Q3|c frac',nQ/tot)
# 3x+13 cycle min 131
x=131;w=[]
while True:
    if x%2: w.append(1);x=(3*x+13)//2
    else: w.append(0);x//=2
    if x==131: break
S,K=len(w),sum(w);c=cnum(w);D=2**S-3**K
print('3x+13 word',''.join(map(str,w)),S,K,'c mod 13',c%13,'c mod 186793',c%186793,'13*c/D',13*c/D)
# -17 cycle (3x-1) and 5x+1
for word,base in [('00011110111',3)]:
    w=[int(ch) for ch in word];S,K=len(w),sum(w);c=cnum(w);print('-17 word D',2**S-3**K,'c mod |D|',c%abs(2**S-3**K))
