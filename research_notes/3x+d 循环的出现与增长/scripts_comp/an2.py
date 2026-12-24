import collections, math
cyc=[l.split()[1:] for l in open('all.txt') if l.startswith('C')]
cyc=[(int(d),int(S),int(K),int(mn)) for d,S,K,mn,mx in cyc]
bad=0; mult=collections.Counter(); byd=collections.defaultdict(collections.Counter)
for d,S,K,mn in cyc:
    D=2**S-3**K
    if D%d: bad+=1
    else: mult[D//d]+=1; byd[d][(S,K,D//d)]+=1
print("cycles violating d|D:",bad)
print("multiplier m=D/d distribution (top):",mult.most_common(15))
for d in (13,-139,-311,1631,-467,5,29):
    print(d, sorted(byd[d].items(), key=lambda t:-t[1])[:6])
# necklace counts for comparison
def neck(S,K):
    g=math.gcd(S,K); tot=0
    for t in range(1,g+1):
        if g%t==0:
            # Burnside: sum over divisors e of g of phi(e) C(S/e,K/e) / S
            pass
    s=0
    for e in range(1,g+1):
        if g%e==0:
            ph=sum(1 for i in range(1,e+1) if math.gcd(i,e)==1)
            s+=ph*math.comb(S//e,K//e)
    return s//S
for d,(S,K) in [(13,(8,5)),(-139,None),(-311,None),(1631,None)]:
    if S is None: continue
print("neck(8,5)=",neck(8,5))
for d in (-139,-311,1631,-467):
    for (S,K,m),n in byd[d].most_common(2): print(d,S,K,"D=",2**S-3**K,"m=",m,"cycles",n,"necklaces",neck(S,K))
