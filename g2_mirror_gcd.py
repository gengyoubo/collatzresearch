"""Exact tests for the two orientations of the G2 triple projection."""
from math import gcd
from g2_triple_dot import check, rem
from g2_ellipse_lift import W
from itertools import combinations


def audit(word, i, j):
    _,info = check(word,i,j)
    (u,v,w),d,H,M,L,E = info[5:]
    P,Q = 3**(word.count("1")//3), 2**(len(word)//3)
    a,b = u-w,v-w
    f,g = gcd(H,L),gcd(H,Q*a+P*b)
    t = gcd(H,a,b)
    assert gcd(f,g)==t
    assert f*g==gcd(H*H,H*a,H*b,E)==t*t*gcd(H//t,E//(t*t))
    D=d*H
    G=gcd(rem(word),D)
    assert D//G==(d//gcd(M,d))*(g//t)*((H//t)//gcd(H//t,E//(t*t)))
    return H,E,f,g,t,G


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    for w,i,j in [('111100111001010',3,7),('111010000101011001001101',8,16),(W,16,32)]:
        print('H,E,h+,h-,t,G:',audit(w,i,j))
    count=0
    for S in range(6,13,3):
        for R in range(3,S,3):
            if 3**R>=2**S: continue
            for pos in combinations(range(S),R):
                word=''.join('1' if i in pos else '0' for i in range(S))
                for i,j in combinations(range(1,S),2):
                    audit(word,i,j)
                    count+=1
    print('cuts:',count)
    s,r=114208327604,72057431991
    for p in (2,3,5,7,11,13):
        P,Q=pow(3,r,p),pow(2,s,p)
        assert ((Q**3-P**3)%p==0)==(p==13)
        print(p,P,Q,(Q**3-P**3)%p)
    R=3*r
    assert (pow(3,R,13)-pow(2,R,13))%13!=0
    assert (5*pow(3,R-2,13)+2**10*(pow(3,R-2,13)-pow(2,R-2,13)))%13==0


if __name__=='__main__':
    main()
