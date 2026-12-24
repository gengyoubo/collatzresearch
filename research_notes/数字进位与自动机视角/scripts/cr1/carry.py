import random, math
from math import gcd
random.seed(1)
s2=lambda n: bin(n).count('1')
def v2(n): return (n&-n).bit_length()-1
def carries(a,b):
    c=0;cnt=0
    while a or b or c:
        t=(a&1)+(b&1)+c; c=t>>1; cnt+=c; a>>=1;b>>=1
    return cnt
# 1. Kummer: s2(a+b)=s2(a)+s2(b)-carries
for _ in range(1000):
    a,b=random.getrandbits(80),random.getrandbits(80)
    assert s2(a+b)==s2(a)+s2(b)-carries(a,b)
# transducer mult by 3 with initial carry d, states
def trans(x,d):
    c=d;out=[];states=set()
    i=0
    while x or c:
        t=3*(x&1)+c; out.append(t&1); c=t>>1; states.add(c); x>>=1
    return int(''.join(map(str,out[::-1])) or '0',2),states
allst=set()
for _ in range(2000):
    x=random.getrandbits(60)|1; y,st=trans(x,1); assert y==3*x+1; allst|=st
print("states for 3x+1 transducer:",sorted(allst))
def word(K):
    S=math.ceil(K*math.log2(3))
    while True:
        pos=sorted(random.sample(range(1,S),K-1))
        s=[0]+pos
        return S,s
def cycleCD(K,S,s):
    D=2**S-3**K
    C=sum(3**(K-1-i)*2**s[i] for i in range(K))
    return C,D
def orbit_d(x,d,K):
    xs=[];us=[]
    for _ in range(K):
        xs.append(x); y=3*x+d; u=v2(y); us.append(u); x=y>>u
    return xs,us,x
# 2. carry balance identity for 3x+D cycles: sum (s2(3x+d)-s2(x))=0 ; for d=1: sum(s2(3x)-s2(x)) = S-K
res=[]
for K in [5,8,13,21]:
    S,s=word(K); C,D=cycleCD(K,S,s)
    xs,us,xend=orbit_d(C,D,K); assert xend==C and sum(us)==S
    g=[gcd(x,D) for x in xs]; assert len(set(g))==1
    lhs=sum(s2(3*x)-s2(x) for x in xs); c1=sum(carries(x,2*x) for x in xs)
    # identity for 3x+D: sum(s2(3x)-s2(x)) = sum(carries(3x,D)) - K*s2(D) + S - S? compute directly
    c2=sum(carries(3*x,D) for x in xs)
    print(K,S,"D=",D,"gcd invariant",g[0],"sum(s2(3x)-s2(x))=",lhs,"c(3x,D) total",c2,"K*s2(D)",K*s2(D), "check", lhs+K*s2(D)-c2)
# 3-adic/ 2-adic tail: period of 2-adic expansion of C/D equals ord_D'(2); tail residues r_j = C_j mod D evolve r -> 3 r 2^{-u}
K=13;S,s=word(K);C,D=cycleCD(K,S,s);xs,us,_=orbit_d(C,D,K)
r=[x%D for x in xs]
for j in range(K):
    assert r[(j+1)%K]==(3*r[j]*pow(2,-us[j],D))%D
print("residue mod D dynamics r->3r2^-u verified; r0=",r[0])
# p|D: return map mod p is translation x -> x + C*2^-S
def factor(n):
    f=[];p=2
    while p*p<=n and p<10**6:
        while n%p==0:f.append(p);n//=p
        p+=1
    return f,n
