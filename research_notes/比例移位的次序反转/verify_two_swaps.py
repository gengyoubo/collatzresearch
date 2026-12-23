from itertools import permutations, product
from fractions import Fraction as F
from math import gcd

a,b = 114208327604,72057431991

def check_orders():
    total = 0
    # Rank of each labelled row at a column. Each step is stationary
    # or swaps one pair. The rank at the end is shifted one row.
    for length in range(2,9):
        for initial in permutations(range(3)):
            for t,s in ((i,j) for i in range(length) for j in range(i+1,length)):
                for actions in product(((0,1),(1,2),(2,0)), repeat=2):
                    rank=list(initial)
                    cols=[]
                    for i in range(length):
                        cols.append(tuple(rank))
                        if i in (t,s):
                            j,k=actions[int(i==s)]
                            if abs(rank[j]-rank[k])!=1: break
                            rank[j],rank[k]=rank[k],rank[j]
                    if len(cols)!=length or abs(cols[s][actions[1][0]]-cols[s][actions[1][1]])!=1: continue
                    if tuple(rank)!=initial[1:]+initial[:1]: continue
                    f=[cols[i][(j+1)%3]>cols[i][j] for j in range(3) for i in range(length)]
                    down=[i for i in range(len(f)) if f[i] and not f[(i+1)%len(f)]]
                    up=[i for i in range(len(f)) if not f[i] and f[(i+1)%len(f)]]
                    assert len(down)==len(up)==1
                    d=(up[0]-down[0])%(3*length)
                    assert length<d<2*length
                    m,n=2*length-d,d-length
                    assert (up[0]+length+m)%(3*length)==down[0]
                    assert (down[0]+length+n)%(3*length)==up[0]
                    total+=1
    print('two-swap schedules:',total)

def check_residues():
    good=[]
    for x in range(1,13):
        y=9*x+2
        if x%2==0 or x%3==0 or ((3*y+1)//2)%2: continue
        if (8*x+1)%3==0: continue
        good.append(x)
        assert y%108==101
        assert 3*(6*x+1)+1==2*y
        assert 3*(8*x+1)+1==2*(12*x+2)
    assert good==[11]
    print('X mod 12:',good)

def check_arcs():
    assert gcd(a,b)==1 and 2*b-a>2
    for j in (-2,-1,1,2):
        m=(-j*pow(b,-1,a))%a
        v=(m*b+j)//a
        n,w=a-m,b-v
        assert a*v-b*m==j and a*w-b*n==-j
        print(j,m,v,n,w)
    # Synthetic affine identities, not cycles.
    count=0
    for M,N,v,w in product(range(1,5),repeat=4):
        if v>M or w>N: continue
        for A,B in product((11,23,35),repeat=2):
            U=2**M*A-3**v*B
            V=2**N*(9*B+2)-3**w*(9*A+2)
            assert (U-11*(2**M-3**v))%12==0
            assert (V-101*(2**N-3**w))%108==0
            Vp=F(V-2*(2**N-3**w),9)
            P=2**(M+N)-3**(v+w)
            assert P*B==3**w*U+2**M*Vp
            assert P*A==3**v*Vp+2**N*U
            count+=1
    print('affine identity tests:',count)

if __name__=='__main__':
    check_orders()
    check_residues()
    check_arcs()
