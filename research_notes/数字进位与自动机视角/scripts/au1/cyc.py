# Enumerate all (K,S,word) with D|C, words given by 0=s0<s1<...<s_{K-1}<S.
# x = C/D is the odd cycle element of the Syracuse-type cycle (3x+1 on Z).
import itertools, math, sys
from collections import Counter
SMAX=int(sys.argv[1])
found=Counter(); prim=set()
def primitive(word):
    n=len(word)
    for p in range(1,n):
        if n%p==0 and word==word[p:]+word[:p]: return False
    return True
for S in range(1,SMAX+1):
    for K in range(1,S+1):
        D=2**S-3**K
        if D==0: continue
        for rest in itertools.combinations(range(1,S),K-1):
            s=(0,)+rest
            C=sum(3**(K-1-i)*2**s[i] for i in range(K))
            if C%D==0:
                x=C//D
                # word in {1,0}: 1 at positions s_i
                w=''.join('1' if j in s else '0' for j in range(S))
                found[x]+=1
                if primitive(w): prim.add((x,w))
print("odd cycle elements x hit (x: #words):",dict(sorted(found.items())))
print("primitive words:",sorted(prim,key=lambda t:(len(t[1]),t)))
