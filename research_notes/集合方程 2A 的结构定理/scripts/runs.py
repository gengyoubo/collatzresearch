import sys
from collections import Counter
def load(files):
    for f in files:
        for line in open(f):
            if not line.startswith('C '): continue
            t=line.split(); a,d,S,K=map(int,t[1:5]); xs=list(map(int,t[5:]))
            yield a,d,S,K,xs
tot=Counter();F=Counter();ex={}
for a,d,S,K,xs in load(sys.argv[1:]):
    n=S
    if n==1 or K==n: continue
    s=[x&1 for x in xs]
    # runs: list of (parity,start,len) cyclic, starting at index 0 (min odd preceded by even)
    runs=[];i=0
    while i<n:
        j=i
        while j<n and s[j]==s[i]: j+=1
        runs.append((s[i],i,j-i)); i=j
    oddr=[r for r in runs if r[0]==1]; evr=[r for r in runs if r[0]==0]
    iM=xs.index(max(xs))
    # run containing iM-1 (odd run ending at M)
    rM=[r for r in oddr if r[1]<=(iM-1)%n<r[1]+r[2]][0]
    P={}
    P['odd_run_to_M_is_longest']= rM[2]==max(r[2] for r in oddr)
    P['even_run_before_min_longest']= evr[-1][2]==max(r[2] for r in evr)
    P['even_run_after_M_longest']= [r for r in evr if r[1]==iM][0][2]==max(r[2] for r in evr) if any(r[1]==iM for r in evr) else False
    # 2-adic injectivity depth
    k=1
    while len(set(x%(2**k) for x in xs))<n: k+=1
    P['_depth']=k
    for kk,v in P.items():
        if kk.startswith('_'): tot[(kk,v-(n-1).bit_length())]+=1; continue
        tot[kk]+=1
        if not v: F[kk]+=1; ex.setdefault(kk,(a,d,S,K,xs[:12]))
for k in tot:
    if isinstance(k,str): print(k,tot[k],"fail",F[k],ex.get(k))
print(sorted((k[1],v) for k,v in tot.items() if isinstance(k,tuple)))
