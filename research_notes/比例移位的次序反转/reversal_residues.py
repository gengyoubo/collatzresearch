from math import gcd
a,b=114208327604,72057431991
def prev(x,h,n,K):
    if x%3==0:return False
    if n==0:return True
    return ((h+b<=3*a-b+K and prev(2*x,h+b,n-1,K)) or
            (x%3==2 and h+b-a>=-K and prev((2*x-1)//3,h+b-a,n-1,K)))

def fw(x,h,n,K):
    for _ in range(n):
        h+=a*(x%2)-b
        if h < -K or h>3*a-b+K:return False
        x=(3*x+1)//2 if x%2 else x//2
    return True

for K in [2,2*b-a-1]:
    R=[2]
    for i in range(2,15):
        n=(i*a-K-1)//b
        R=[x for u in R for x in range(u,3**i,3**(i-1)) if prev(x,0,n,K) and prev(9*x+2,2*a,n,K)]
        if i in (7,10,14):
            m=gcd(3**i,*(x-R[0] for x in R))
            print(K,'past',n,len(R),m,R[0]%m)
    B=[3]
    for i in range(3,17):
        B=[x for u in B for x in (u,u+2**(i-1)) if fw(x,0,i,K) and fw(9*x+2,2*a,i,K)]
        if i in (7,10,16):
            m=gcd(2**i,*(x-B[0] for x in B))
            print(K,'future',i,len(B),m,B[0]%m)
