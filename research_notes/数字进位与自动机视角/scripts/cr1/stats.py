import random, math, statistics as st
random.seed(7)
s2=lambda n: bin(n).count('1')
def v2(n): return (n&-n).bit_length()-1
def s3(n):
    t=0
    while n: t+=n%3; n//=3
    return t
def nd3(n): return len(str(n)) and int(math.log(n,3))+1
def carries(a,b):
    c=0;cnt=0
    while a or b or c:
        t=(a&1)+(b&1)+c; c=t>>1; cnt+=c; a>>=1;b>>=1
    return cnt
def feats(xs,us):
    # per-element normalized: carry density of x+2x, s2 density, s3 density(base3 digit mean /1), mean u
    cd=[carries(x,2*x)/x.bit_length() for x in xs]
    hd=[s2(x)/x.bit_length() for x in xs]
    td=[s3(x)/nd3(x) for x in xs]
    # trailing-run: run length of 1s at bottom of x (determines u of next? ) 
    tr=[v2(x+1) for x in xs]
    return st.mean(cd),st.mean(hd),st.mean(td),st.mean(us),st.mean(tr)
def orbit(x,d,K):
    xs=[];us=[]
    for _ in range(K):
        xs.append(x); y=3*x+d; u=v2(y); us.append(u); x=y>>u
    return xs,us,x
def show(name,rows):
    cols=list(zip(*rows))
    print(f"{name:28s}", "  ".join(f"{st.mean(c):.4f}±{st.pstdev(c):.4f}" for c in cols))
print("cols: carry-dens(x+2x), s2-dens, s3-dens, mean u, mean trailing-1s(x)")
# (a) scaled cycles
for K in [40,200]:
    rows=[]
    for _ in range(40):
        S=math.ceil(K*math.log2(3)); s=[0]+sorted(random.sample(range(1,S),K-1))
        D=2**S-3**K; C=sum(3**(K-1-i)*2**s[i] for i in range(K))
        xs,us,e=orbit(C,D,K); assert e==C
        rows.append(feats(xs,us))
    show(f"3x+D cycles K={K}",rows)
# (b) 3x+1 orbit segments near 2^60 and 2^200
for B in [60,200]:
  for K in [40,200]:
    rows=[]
    for _ in range(40):
        x=random.getrandbits(B)|(1<<(B-1))|1
        xs,us,_=orbit(x,1,K)
        if min(xs)<2**20: continue
        rows.append(feats(xs,us))
    show(f"3x+1 seg 2^{B} K={K}",rows)
# (c) actual 3x+d cycles, d<=500 odd, coprime 3; find by iterating from small x
rows=[];cnt=0
for d in range(5,501,2):
    if d%3==0: continue
    seen=set()
    for x0 in range(1,2000,2):
        x=x0;path=[]
        for _ in range(500):
            y=3*x+d; x=y>>v2(y)
        # x is in cycle (probably)
        cyc=[x];z=x
        while True:
            y=3*z+d; z=y>>v2(y)
            if z==x or len(cyc)>2000: break
            cyc.append(z)
        key=min(cyc)
        if key in seen or gcd if False else key in seen: continue
        seen.add(key)
        if math.gcd(key,d)!=1 or len(cyc)<10: continue
        xs,us,_=orbit(key,d,len(cyc))
        rows.append(feats(xs,us)); cnt+=1
show(f"3x+d cycles d<=500 K>=10 n={cnt}",rows)
# (d) 3x-1 cycle 17..
xs,us,_=orbit(17,-1,7) if False else (None,None,None)
x=17;xs=[];us=[]
for _ in range(7):
    xs.append(x); y=3*x-1; u=v2(y); us.append(u); x=y>>u
print("3x-1 cycle 17:",xs, "back",x)
show("3x-1 cycle(17)",[feats(xs,us)])
print("random odd ints reference:")
show("random 2^80",[feats([random.getrandbits(80)|1|(1<<79) for _ in range(40)],[2]) for _ in range(40)])
