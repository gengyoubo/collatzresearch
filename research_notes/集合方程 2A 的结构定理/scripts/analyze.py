# Measure candidate invariants for every cycle; report 100%-properties and counterexamples.
import sys, math
from math import gcd
from collections import Counter, defaultdict
def T(x,a,d): return (a*x+d)//2 if x&1 else x//2
def load(files):
    for f in files:
        for line in open(f):
            if not line.startswith('C '): continue
            t=line.split(); a,d,S,K=map(int,t[1:5]); xs=list(map(int,t[5:]))
            assert len(xs)==S
            yield a,d,S,K,xs
def props(a,d,S,K,xs):
    P={}
    n=S; A=set(xs); m=xs[0]; M=max(xs)
    odd=[x for x in xs if x&1]; ev=[x for x in xs if not x&1]
    P['min_odd']= m&1==1
    P['max_even']= M%2==0
    P['max_2mod4']= M%4==2
    P['pred_min_is_2min']= xs[-1]==2*m
    P['T(min)_odd']= T(m,a,d)&1==1
    P['sign(2^S-a^K)=sign(d)']= (2**S-a**K>0)==(d>0)
    P['no_mult_of_a']= all(x%a for x in xs)
    # residue theorem x_i = d*2^{-g_i} mod a, g_i = distance to previous odd element
    inv2=pow(2,-1,a); ok=True
    if K>0:
        for i in range(n):
            g=1
            while not xs[(i-g)%n]&1: g+=1
            if (xs[i]-d*pow(inv2,g,a))%a: ok=False;break
    P['residue_mod_a_law']=ok
    # level crossing identity, check at t = v and v+1/2 (use 2t integers)
    ok=True
    pts=set()
    for v in xs: pts.add(2*v); pts.add(2*v+1)
    if n<=3000:
      for tt in pts:
        up=sum(1 for x in xs if 2*x<tt<=2*T(x,a,d)); dn=sum(1 for x in xs if 2*T(x,a,d)<tt<=2*x)
        if up!=dn: ok=False;break
    P['level_crossing']=ok
    P['minA0_eq_2min']= (min(ev)==2*m) if ev else False
    P['max=(a*maxA1+d)/2']= M==(a*max(odd)+d)//2 if odd else False
    P['sum_identity']= sum(xs)==(a-1)*sum(odd)+K*d
    g=0
    for x in xs: g=gcd(g,x)
    P['gcd1']= g==1
    P['only_min_below_2min']= all(not(m<x<2*m) for x in xs)
    # odd runs
    runs=[]; i=0
    # rotate so that we start at an odd element preceded by even (min is such unless pred odd)
    r=0
    s=[x&1 for x in xs]
    starts=[i for i in range(n) if s[i]==1 and s[i-1]==0]
    runlen={}
    for st in starts:
        L=0
        while s[(st+L)%n]==1: L+=1
        runlen[st]=L
    if 0 in runlen and runlen:
        P['min_starts_longest_oddrun']= runlen[0]==max(runlen.values())
    else: P['min_starts_longest_oddrun']=False
    # Sidon & 3AP for moderate n
    if n<=400:
        sums=set(); sid=True
        for i in range(n):
            for j in range(i,n):
                v=xs[i]+xs[j]
                if v in sums: sid=False;break
                sums.add(v)
            if not sid: break
        P['Sidon']=sid
        srt=sorted(xs); ap=False
        for i in range(n):
            for j in range(i+1,n):
                if 2*srt[j]-srt[i] in A: ap=True;break
            if ap:break
        P['no_3AP']= not ap
    return P
if __name__=="__main__":
    files=sys.argv[1:]
    tot=Counter(); fail=defaultdict(list); N=0; Nsmall=0
    for a,d,S,K,xs in load(files):
        N+=1
        P=props(a,d,S,K,xs)
        for k,v in P.items():
            tot[k]+=1
            if not v and len(fail[k])<6: fail[k].append((a,d,S,K,xs[:8]))
            if not v: tot[k+'#F']+=1
    print("cycles",N)
    for k in sorted(set(k for k in tot if not k.endswith('#F'))):
        f=tot.get(k+'#F',0); print(f"{k:32s} tested={tot[k]:7d} fail={f:7d}", "" if f==0 else fail[k][:3])
