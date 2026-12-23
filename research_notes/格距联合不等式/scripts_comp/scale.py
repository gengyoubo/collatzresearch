import sys, math, collections
d=collections.defaultdict(list)
for f in sys.argv[1:]:
    for l in open(f):
        p=l.split(); S,K,D,b=int(p[0]),int(p[1]),int(p[2]),int(p[3])
        if K==0 or D<0 or p[8]=='01': continue
        m=[int(x) for x in p[4:8]]
        d[S].append((math.log2(m[3]/D),math.log2(b),math.log2(m[0]/D),math.log2(m[2]/D)))
print('S  n  med_log2F3  max_log2F3  med_log2(1/b)  med_log2F3+3log2S  med_log2F1  med_log2F2b')
for S in sorted(d):
    if S<8: continue
    L=d[S]; f=sorted(x[0] for x in L); bb=sorted(-x[1] for x in L); f1=sorted(x[2] for x in L); f2=sorted(x[3] for x in L)
    m=len(L)//2
    print(f"{S:2d} {len(L):6d} {f[m]:8.2f} {f[-1]:8.2f} {bb[m]:8.2f} {f[m]+3*math.log2(S):8.2f} {f1[m]:7.2f} {f2[m]:7.2f}")
