"""Exact all-cut audit. Run with python -B g2_ellipse_lift.py."""
from fractions import Fraction
from itertools import combinations
from g2_triple_dot import check, rem

W = "0000111110101111" "1011011010101101" "1100101100111011"
P, Q = 3**10, 2**16
D = Q**3-P**3


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    assert W not in (W+W)[1:-1]
    assert W.count('1') == 30 and len(W)==48
    assert 2**(48*30)>8*3**900 and 2**95<3**60
    x = Fraction(rem(W),D)
    start = x
    for bit in W:
        assert x.denominator == 6487 and x.numerator%2 == int(bit)
        x = (3*x+1)/2 if bit=='1' else x/2
    assert x == start
    count = 0
    for t in range(48):
        word = W[t:]+W[:t]
        for i,j in combinations(range(1,48),2):
            key,info = check(word,i,j)
            (u,v,w),d,H,M,L,E = info[5:]
            K = (P+2*Q)*(u-w)-(2*P+Q)*(v-w)
            assert key == (False,True,True)
            assert K%H==0
            k,l,m = L//H,K//H,E//H
            assert 4*m==3*k*k+l*l and (l+k)%2==0
            y = (l+k)//2
            assert (u-Q*y)%d != 0
            assert P*P*u+P*Q*v+Q*Q*w == H*(u-Q*y)
            if (t,i,j)==(0,16,32):
                print('X,Y,Z:',start,start+y,start+k)
                print('k,l,m:',k,l,m,'residue:',(u-Q*y)%d)
            count += 1
    print('cuts checked:',count)


if __name__=='__main__':
    main()
