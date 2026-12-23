"""Compare h-statistics of E2-divisible words with (a) uniform words, (b) (n1,n2)-stratified random words.
python -I stats_div.py [alpha_mode L|W|O] """
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle, glob, random, math
from fractions import Fraction as F
from hlib import stats, KEYS
from xlist import fate
random.seed(12345)
mode = sys.argv[1] if len(sys.argv)>1 else 'L'
K = 20
def rand_half(p,n):
    pos=set(random.sample(range(p),n)); return [1 if k in pos else 0 for k in range(p)]
def mean_sd(rows,k):
    v=[r[k] for r in rows]; m=sum(v)/len(v); s=math.sqrt(sum((x-m)**2 for x in v)/max(1,len(v)-1)); return m,s
show=['n1','n2','maxabs','rng','var','ndist','ac1','even','mod3_0','pal','palc','palfrac','per','sq','perle_p']
for f in sorted(glob.glob('div_*.pkl'), key=lambda s:int(s.split('_')[1])):
    p,r,P,B,res,xs=pickle.load(open(f,'rb'))
    if B==1: continue
    gen=[w for w,x in zip(res,xs) if fate(x,2*p)[1] is None]
    for label,D in (('ALL',res),('GEN',gen)):
        if len(D)<10: continue
        SD=[stats(w,p,mode,r) for w in D]
        ST=[]
        for w in D:
            n1,n2=sum(w[:p]),sum(w[p:])
            for _ in range(K): ST.append(stats(rand_half(p,n1)+rand_half(p,n2),p,mode,r))
        U=[stats([random.randint(0,1) for _ in range(2*p)],p,mode,r) for _ in range(5000)]
        print(f"== (p,r)=({p},{r}) {label} N={len(D)} alpha={mode}")
        print(f"   {'stat':8s} {'div':>8s} {'strat':>8s} {'z':>6s} {'unif':>8s}")
        for k in show:
            md,_=mean_sd(SD,k); ms,ss=mean_sd(ST,k); mu,_=mean_sd(U,k)
            z=(md-ms)/(ss/math.sqrt(len(D))) if ss>0 else float('nan')
            print(f"   {k:8s} {md:8.3f} {ms:8.3f} {z:6.1f} {mu:8.3f}")
