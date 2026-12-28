"""Part XVI: primitive necklaces, floor defects, and exact holes on the integer ray."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from long_edge_gaps import Shape, affine, bits, profile


def necklaces(n):
    # Binary Lyndon words of length n, one orientation per primitive necklace.
    a=[0]*(n+1)
    def visit(i,p):
        if i>n:
            if p==n:
                yield ''.join(map(str,a[1:]))
            return
        a[i]=a[i-p]
        yield from visit(i+1,p)
        if a[i-p]==0:
            a[i]=1
            yield from visit(i+1,i)
    yield from visit(1,1)


def analyse(w):
    S,R=len(w),w.count('1')
    P,C=affine(w)
    D=(1<<S)-P
    g=gcd(C,D)
    q=abs(D)//g
    a=(C//g)*(1 if D>0 else -1)
    first=a
    A=[]; E=[]
    m=0
    for b in map(int,w):
        A.append(a)
        assert a%2==b and gcd(a,q)==1
        assert R==0 or a%3
        nxt=(3**b*a+q*b)//2
        e=2*(nxt//q)-3**b*(a//q)-b
        assert e in range(-1,3**b)
        assert q*e==3**b*(a%q)-2*(nxt%q)
        E.append(e)
        m=max(m,min(a%q,(-a)%q))
        a=nxt
    assert a==first
    if q==1:
        assert not any(E)
    else:
        if D>0:
            assert -1 in E and any((a//q)%2!=int(b) for a,b in zip(A,w))
            assert 4*m>q
            if 3*m<q:
                assert (6*m)**R >= (1<<S)*(q-2*m)**R
        else:
            assert max(E)>0 and any(b=='1' and (a//q)%3!=2 for a,b in zip(A[1:]+A[:1],w))
            assert 5*m>q
        ecount=sum(e!=0 for e in E)
        k=0
        while 3**k<q:
            k+=1
        assert ecount*(q-1).bit_length()>=S and ecount*k>=R
        assert q%2 and q%3
    return D,q,A,E,Fraction(m,q)


def compare(limit=18):
    counts={}
    groups=Counter()
    for S in range(1,limit+1):
        total=0
        for w in necklaces(S):
            total+=1
            D,q,A,E,r=analyse(w)
            sign='zero' if A[0]==0 else ('positive' if D>0 else 'negative')
            groups[sign,'Z' if q==1 else 'Q-Z']+=1
            if q==1:
                print('integer',w,A)
        assert sum(d*counts[d] for d in counts if S%d==0)+S*total==1<<S
        counts[S]=total
    print('primitive necklaces',sum(groups.values()),dict(groups))
    for w in ['10','1','110','11110111000','001','0111','11100110','0011']:
        D,q,A,E,r=analyse(w)
        print(w,[str(Fraction(a,q)) for a in A],E,r)


def pieces(values):
    """Minimal disjoint interval/AP pieces in increasing order."""
    x=sorted(values)
    j=N=0
    while j<len(x):
        N+=1
        if j+1==len(x):
            break
        step=x[j+1]-x[j]
        j+=2
        while j<len(x) and x[j]-x[j-1]==step:
            j+=1
    return N


def gap_tests():
    for S,R in ((8,5),(16,10),(27,17),(54,34),(319,201)):
        o=Shape(S,R,0,0,S,R)
        D=(1<<S)-3**R
        row={0:1}
        W=0
        for i in range(1,S+1):
            J=o.row(i)
            W=max(W,len(J)-1)
            row={j:row.get(j,0)+row.get(j-1,0) for j in J}
        N=row[R]
        assert W==R*(S-R)//S
        lo,hi=o.extrema(0,0,S,R)
        g=1<<next(i for i in range(R) if o.gaps[i]>0)
        hull=(hi-lo)//g+1
        bound=(N+(2<<W)-2)//((2<<W)-1)
        integer_hits=[]
        for n in range((lo+D-1)//D,hi//D+1):
            if (n*D-lo)%g:
                continue
            integer_hits.append(n)
            v=bits(n,S)
            assert (v.count('1')!=R or
                    any(v[:i].count('1') not in o.row(i) for i in range(S+1)) or
                    affine(v)[1]!=n*D)
        print('S R W N hull holes pieces>= integer-holes',S,R,W,N,hull,hull-N,bound,len(integer_hits))
        if S<=16:
            vals=[]
            for w in map(''.join,product('01',repeat=S)):
                if w.count('1')==R and all(w[:i].count('1') in o.row(i) for i in range(S+1)):
                    vals.append(affine(w)[1])
            assert N==len(set(vals)) and gcd(*(c-lo for c in vals))==g
            assert pieces(vals)>=bound
            print('exact disjoint pieces',pieces(vals))
        if S in (16,27,54):
            for M in (1,3,9,27,81):
                B=profile(o,S,M)[R]
                size=sum((b-a)//h+1 if h else 1 for a,b,h in B.values())
                num=sum(any(a<=n*D<=b and (h==0 or (n*D-a)%h==0) for a,b,h in B.values())
                        for n in integer_hits)
                assert N<=size<=hull
                print('  M, holes, integer-holes',M,size-N,num)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    compare()
    gap_tests()
