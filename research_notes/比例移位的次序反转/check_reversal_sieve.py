"""Independent exact checks of the sieve bounds, survivors and CRT counts."""
from fractions import Fraction as F
from bisect import bisect_left
from math import gcd

a,b=114208327604,72057431991
W=5*a//2
slack=W-3*a+b
cap=2**73
main_results=[
    (69759,13402,718943399,147,4042134449884945414847),
    (50127,4667,179901933,115,309328021263877720391),
    (25980,4667,93239644,115,309328021263877720391),
    (25980,4874,97375995,123,5104383973367539770983),
    (21084,4874,79025018,123,5104383973367539770983),
]

def log_interval(x):
    t=F(x-1,x+1)
    n=60
    lo=2*sum(t**j/j for j in range(1,2*n,2))
    return lo,lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))

def bounds():
    l,u=log_interval(2)
    v,w=log_interval(3)
    assert gcd(a,b)==1 and 3*b<2*a and a<2*b
    assert W<2*a+b and slack*5<a and W*2==5*a
    assert F(16,10**12)<3*(a*l-b*w)<3*(a*u-b*v)<F(2,10**11)
    # 3^(1/5) < 5/4, exp(Lambda) < 101/100
    assert F(5,4)**5>3 and F(5,4)*F(101,100)*b*10**12/16<cap

def forward(x,h,n,L,U):
    for j in range(n):
        h+=a*(x%2)-b
        x=(3*x+1)//2 if x%2 else x//2
        if not L<=h<=U:return j
    return n

def past(x,h,n,L,U):
    states={(x,h)}
    for _ in range(n):
        new=set()
        for val,z in states:
            if z+b<=U:new.add((2*val,z+b))
            if z+b-a>=L and val%3==2:new.add(((2*val-1)//3,z+b-a))
        states={(v,z) for v,z in new if v%3}
        if not states:return False
    return True

def audit(i):
    L,U=-((i+1)*slack//5),W-i*slack//5
    nr,nf,count,best,witness=main_results[i]
    assert min(forward(witness,0,500,L,U),forward(9*witness+2,2*a,500,L,U))==best
    assert witness<cap and witness%12==11
    R=[2]
    for k in range(2,29):
        n=(k*a+L-1)//b
        assert n*b-L<k*a
        R=[x for u in R for x in range(u,3**k,3**(k-1))
           if past(x,0,n,L,U) and past(9*x+2,2*a,n,L,U)]
    assert len(R)==nr and witness%3**28 in R
    B=[1]
    for f in range(2,30):
        B=[x for u in B for x in (u,u+2**(f-1))
           if forward(x,0,f,L,U)==f and forward(9*x+2,2*a,f,L,U)==f]
    assert len(B)==nf and witness%2**29 in B
    # Independently count X=v+2^29 t via sorted cyclic intervals mod 3^28.
    m=3**28
    inv=pow(2**29,-1,m)
    r=sorted(x*inv%m for x in R)
    both=r+[x+m for x in r]
    total=0
    for v in B:
        start=v*inv%m
        size=1+(cap-1-v)//2**29
        assert size<m
        total+=bisect_left(both,start+size)-bisect_left(both,start)
    assert total==count
    print(i,nr,nf,total,best,flush=True)

if __name__=='__main__':
    bounds()
    for i in range(5): audit(i)

