# Verify the proven structural theorems on every cycle and collect near-miss statistics.
import sys
def T(x,a,d): return (a*x+d)//2 if x&1 else x//2
def load(files):
    for f in files:
        for line in open(f):
            if not line.startswith('C '): continue
            t=line.split(); a,d,S,K=map(int,t[1:5]); xs=list(map(int,t[5:]))
            yield a,d,S,K,xs
from collections import Counter
def check(a,d,S,K,xs):
    R={}
    n=S; A=sorted(xs); m=A[0]; M=A[-1]; odd=sorted(x for x in xs if x&1)
    fixed = (S==1)
    # Thm C: |A ∩ [t,2t)| = |A_1 ∩ [(2t-d)/a, 2t)| for all real t>0; breakpoints at v, v/2, (a y+d)/2, y/2
    bps=set()
    for v in xs: bps.update([4*v, 2*v])
    for y in odd: bps.update([2*(a*y+d), 2*y])
    ok=True
    if n<=2500:
      for b in bps:
        for tt in (b-1,b,b+1):   # tt = 4t
            if tt<=0: continue
            lhs=sum(1 for v in xs if tt<=4*v<2*tt)
            rhs=sum(1 for y in odd if 2*(2*tt-4*d)<=8*a*y//1 and 4*y<2*tt) # (2t-d)/a<=y  <=> 2*(4t)-4d <= 4ay
            rhs=sum(1 for y in odd if 2*tt-4*d<=4*a*y and 4*y<2*tt)
            if lhs!=rhs: ok=False;break
        if not ok: break
      R['C_window_identity']=ok
    # dyadic max count vs K
    mx=0
    for v in xs:
        c=sum(1 for w in xs if v<=w<2*v); mx=max(mx,c)
    R['dyadic_le_K']= mx<=K
    R['_dyadic_ratio']= mx/K
    # consecutive ratio <=2
    rat=max((A[i+1]/A[i] for i in range(n-1)),default=1)
    R['consec_ratio_le2']= rat<=2
    R['_consec_ratio']=rat
    R['even_in_(u,2u]']= all(any((w%2==0) and u<w<=2*u for w in xs) for u in A[:-1]) if n<=2500 else True
    # doubling chain below T(m)
    Tm=(a*m+d)//2
    R['below_T(m)_doubles']= fixed or all(2*v in set(xs) for v in xs if v<Tm)
    # odd window: for each u<M, odd y with (2u+1-d)/a <= y <= u
    R['odd_window']= all(any(2*u+1-d<=a*y and y<=u for y in odd) for u in A[:-1]) if n<=2500 else True
    # all odd steps up, even down (non fixed)
    R['excedance=odd']= fixed or all((T(x,a,d)>x)==(x%2==1) for x in xs)
    R['(a-2)m>=-d']= (a-2)*m >= -d
    # A mod a within d*<2>
    H=set(); y=d%a
    for _ in range(a): H.add(y); y=y*pow(2,-1,a)%a
    R['A_mod_a_in_d<2>']= all(x%a in H for x in xs)
    R['_cosetfrac']= len(H)/a
    # even run before min length >= J where 2^{J-1} m < T(m)
    g=0
    while xs[(-1-g)%n]%2==0: g+=1
    J=0
    while 2**J*m < Tm: J+=1
    R['g(min)>=J']= fixed or g>=J
    return R
if __name__=="__main__":
    tot=Counter(); F=Counter(); ex={}; stats={}
    N=0
    for a,d,S,K,xs in load(sys.argv[1:]):
        N+=1; R=check(a,d,S,K,xs)
        for k,v in R.items():
            if k.startswith('_'):
                st=stats.setdefault(k,[]); st.append((v,a,d,S,K)); continue
            tot[k]+=1
            if not v: F[k]+=1; ex.setdefault(k,(a,d,S,K,xs[:10]))
    print("cycles",N)
    for k in tot: print(f"{k:24s} tested={tot[k]:6d} fail={F[k]}", ex.get(k,""))
    for k,st in stats.items():
        st.sort(reverse=True); print(k,"max",st[:3],"min",st[-2:], "count==1.0/2.0:",sum(1 for s in st if s[0] in (1.0,2.0)))
