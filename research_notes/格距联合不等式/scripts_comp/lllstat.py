import random, math, collections
exec(open('lllt.py').read().split("if __name__")[0])
random.seed(11)
lyn={}
for f in ['lyn18.txt','lyn20.txt','lyn22.txt']:
    for l in open(f):
        p=l.split()
        if int(p[1])>0 and int(p[2])>0 and p[8]!='01': lyn.setdefault(int(p[0]),[]).append((int(p[3]),p[8]))
for S in (18,20,22):
    L=lyn[S]; samp=random.sample(L,120)
    small=sorted(L)[:20]   # smallest b (hardest)
    for tag,ws in (('random',samp),('smallest-b',small)):
        tight=0; sup=[]; li=collections.Counter()
        for b,w in ws:
            S_,K,D,b2,out=tradeoff(w,[1])
            F,linf,supp=out[0][1]
            if round(F*b2)==1: tight+=1
            sup.append(supp); li[linf]+=1
        sup.sort()
        print(f"S={S} {tag:10s} n={len(ws)}: LLL(A=1) gives |L|=1/b exactly in {tight}; support median {sup[len(sup)//2]} max {sup[-1]}; |lam|inf dist {dict(li)}; b range {min(b for b,_ in ws)}..{max(b for b,_ in ws)}")
