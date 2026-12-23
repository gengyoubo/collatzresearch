import sys,collections,math
rows=[]
for f in sys.argv[1:]:
    for line in open(f):
        p=line.split(); S,K=int(p[0]),int(p[1])
        if K==0: continue
        rows.append((S,K,int(p[2]),int(p[3]),[int(x) for x in p[4:8]],p[8]))
byS=collections.defaultdict(list)
for r in rows: byS[r[0]].append(r)
print('S | top-3 F3 among nontrivial D>0 (F3, K, D, b, word) | max F3 among D<0 with b>=2 | #b>=2 & F3>=1 | min F3*S^2')
for S in sorted(byS):
    pos=sorted([r for r in byS[S] if r[2]>0 and r[5]!='01'],key=lambda r:-r[4][3]/r[2])
    neg=[r for r in byS[S] if r[2]<0 and r[3]>=2]
    nb=sum(1 for r in byS[S] if r[3]>=2 and r[4][3]>=abs(r[2]))
    mneg=max([r[4][3]/abs(r[2]) for r in neg],default=float('nan'))
    print(S,'|',' ; '.join(f"{r[4][3]/r[2]:.4g},{r[1]},{r[2]},{r[3]},{r[5]}" for r in pos[:3]),'|',f"{mneg:.4g}",'|',nb)
