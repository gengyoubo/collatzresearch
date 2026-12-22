"""Two projections of one odd step. Independent exact-integer cut checks."""
from itertools import combinations
from math import gcd
from g2_triple_dot import rem
from g2_ellipse_lift import W


def audit(word):
    S,R=len(word),word.count('1')
    s,r=S//3,R//3
    P,Q=3**r,2**s
    d,H=Q-P,P*P+P*Q+Q*Q
    D=d*H
    pos=[i for i,b in enumerate(word) if b=='1']
    starts=pos[::r]
    lens=[(starts[(i+1)%3]-starts[i])%S for i in range(3)]
    idx=next(i for i in range(3) if lens[i]>=s and lens[i-1]<=s)
    t=starts[idx]
    z=word[t:]+word[:t]
    a,c=lens[idx],lens[idx-1]
    A,B,C=z[:a],z[a:S-c],z[S-c:]
    assert A[0]==B[0]==C[0]=='1' and a>=s and s>=c
    u,v,w=rem(A),2**(a-s)*rem(B),2**(s-c)*rem(C)
    uu,vv,ww=6*rem(A[1:]),3*v,2**(s-c)*rem(C+'1')
    assert (uu,vv,ww)==(3*u-P,3*v,3*w+Q)
    M,L=u+v+w,P*(u-w)+Q*(v-w)
    MM,LL=uu+vv+ww,P*(uu-ww)+Q*(vv-ww)
    X,Y=rem(z),rem(z[1:]+z[0])
    assert X==P*P*u+P*Q*v+Q*Q*w
    assert 2*Y==P*P*uu+P*Q*vv+Q*Q*ww==3*X+D
    assert MM==3*M+d and LL==3*L-H
    g,h=gcd(M,MM),gcd(L,LL)
    G=gcd(X,D)
    assert gcd(X+D,Y-D)==gcd(4,Y-D)*G and G==g*h
    assert g==gcd(d,M)==gcd(d,X+D)==gcd(d,Y-D)
    assert h==gcd(H,L)==gcd(H,X+D)==gcd(H,Y-D)
    return t,(a,len(B),c),(M,MM),(L,LL),(g,h),G,D//G


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Keep assertions enabled")
    n=0
    for S in range(6,16,3):
        for R in range(3,S,3):
            if 3**R>=2**S: continue
            for pos in combinations(range(S),R):
                w=''.join('1' if i in pos else '0' for i in range(S))
                audit(w)
                n+=1
    print('words:',n)
    for w in (W,'111100111001010','111010000101011001001101','1'*15+'0'*9,'10'*3):
        print(w,audit(w))
