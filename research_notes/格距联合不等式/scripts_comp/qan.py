import collections, math
rows=[l.split() for l in open('qres.txt')]
rows=[(int(a),int(b),int(c),int(d),int(e),int(f),int(g),int(h)) for a,b,c,d,e,f,g,h,_ in rows]
names=['F1','F2a','F2b','F3']
for sg in (1,-1):
    R=[r for r in rows if r[0]==sg and not (r[1]==1)]
    print(f"sign {sg:+d} (3x{'+' if sg>0 else '-'}q), q>1: cycles {len(R)}")
    for i in range(4):
        RR=[r for r in R if r[4+i]>=0]
        lt=sum(1 for r in RR if r[4+i]<r[1])
        eq=sum(1 for r in RR if r[4+i]==1)
        print(f"   {names[i]}: evaluated {len(RR)}, F<1 (i.e. q*F<q): {lt} ({lt/len(RR):.4f}); q*F==1 (tight, F=1/b): {eq}")
    # failures list for F3
    fl=[r for r in R if r[7]>=r[1]]
    print('   F3>=1 examples:',[(r[1],r[2],r[3],r[7]) for r in fl[:15]], 'total',len(fl))
    fl=[r for r in R if r[6]>=r[1]]
    print('   F2b>=1 count',len(fl),'examples',[(r[1],r[2],r[3],r[6]) for r in fl[:10]])
    # by q bucket
    bk=collections.defaultdict(lambda:[0,0])
    for r in R:
        if r[7]<0: continue
        k=int(math.log10(r[1])); bk[k][0]+=1; bk[k][1]+= r[7]<r[1]
    print('   F3<1 fraction by decade of q:',dict(bk))
