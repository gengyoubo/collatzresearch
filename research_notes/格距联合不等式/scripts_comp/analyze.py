import sys, math, glob, collections
files=sys.argv[1:]
names=['F1 x_min','F2a |y_u-3^g y_v|','F2b |2^e y_u-3^g y_v|','F3 supp<=3 |l|<=2']
rows=[]
for f in files:
    for line in open(f):
        p=line.split()
        S,K=int(p[0]),int(p[1])
        if K==0: continue
        D,b=int(p[2]),int(p[3]); V=[int(x) for x in p[4:8]]; w=p[8]
        rows.append((S,K,D,b,V,w))
print('words',len(rows))
# (A) check: G | V and V>=G
bad=0
for S,K,D,b,V,w in rows:
    G=abs(D)//b
    for v in V:
        if v<=0 or v%G: bad+=1
print('(A) violations (V not positive multiple of G):',bad)
# per S stats
byS=collections.defaultdict(list)
for r in rows: byS[r[0]].append(r)
print('\nS  #D>0  #D<0 | frac(F<1) among nontrivial D>0 for F1 F2a F2b F3 | #D<0 with F<1 (F1..F3) | median log2(bF) F1,F2a,F2b,F3 | median log2 b (D>0)')
for S in sorted(byS):
    R=byS[S]; pos=[r for r in R if r[2]>0 and r[5]!='01']; neg=[r for r in R if r[2]<0]
    fr=[sum(1 for r in pos if r[4][i]<abs(r[2]))/max(1,len(pos)) for i in range(4)]
    ng=[sum(1 for r in neg if r[4][i]<abs(r[2])) for i in range(4)]
    def med(L):
        L=sorted(L); return L[len(L)//2] if L else float('nan')
    mb=[med([math.log2(r[4][i]//(abs(r[2])//r[3])) for r in pos]) for i in range(4)]
    lb=med([math.log2(r[3]) for r in pos])
    print(f"{S:2d} {len(pos):6d} {len(neg):5d} | "+' '.join(f"{x:.4f}" for x in fr)+" | "+' '.join(str(x) for x in ng)+" | "+' '.join(f"{x:5.1f}" for x in mb)+f" | {lb:5.1f}")
# failures of (B) on D>0 nontrivial, per candidate
for i in range(4):
    fails=[r for r in rows if r[2]>0 and r[5]!='01' and r[4][i]>=abs(r[2])]
    print(f"\n{names[i]}: D>0 nontrivial words with F>=1: {len(fails)}")
    bySK=collections.Counter((r[0],r[1]) for r in fails)
    print('  by (S,K):',sorted(bySK.items())[:40])
    for r in fails[:12]:
        S,K,D,b,V,w=r; print(f"   S={S} K={K} D={D} b={b} F={V[i]/abs(D):.4f} w={w}")
# 1/b-tightness: how often F == 1/b exactly
print()
for i in range(4):
    pos=[r for r in rows if r[2]>0 and r[5]!='01']
    t=sum(1 for r in pos if r[4][i]==abs(r[2])//r[3])
    print(f"{names[i]}: F==1/b exactly on {t}/{len(pos)} D>0 words")
