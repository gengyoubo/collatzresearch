"""Exact normalized certificates. Run python -B g7_normalized.py."""
from collections import Counter
from functools import lru_cache
from math import gcd, comb
from g7_coprime import paths
from g7_sparse_cuts import heights_and_values, cuts, word485


def numerator(w):
    c = 0
    for i,x in enumerate(w):
        if x:
            c = 3*c + 2**i
    return c


def at_peak(w):
    h,_,_ = heights_and_values(w)
    j = h.index(max(h))
    return tuple(w[j:]+w[:j])


@lru_cache(maxsize=30000)
def window(s,r,u,w):
    """Only two boundaries as input. Caller supplies a feasible peak window."""
    k,l = len(u),len(w)
    b = sum(w)
    m,n = s-k-l,r-sum(u)-b
    assert 0 <= n <= m
    D = 2**s-3**r
    M = 2**k*3**b
    C0 = numerator(u)*3**(n+b) + 2**(s-l)*numerator(w)
    L = 3**n-2**n
    U = 0
    for j in range(n):
        last = min(m-n+j,(sum(u)+j)*s//r-k)
        assert last>=j
        U = 3*U + 2**last
    a = C0*pow(D,-1,M)%M
    T = (a*D-C0)//M
    T = L+(T-L)%D
    lift,rem = divmod(C0+M*T,D)
    assert not rem and lift%M==a and L<=T<L+D
    return C0,M,L,U,T,lift


def count_completions(s,r,u,w):
    dp = {0:1}
    for i in range(s):
        nxt = Counter()
        bits = (u[i],) if i<len(u) else (w[i-s],) if i>=s-len(w) else (0,1)
        for t,count in dp.items():
            for x in bits:
                if r*(i+1)<=s*(t+x)<=s*r:
                    nxt[t+x] += count
        dp = nxt
    return dp[r]


def farey(lo,hi,D):
    """Neighbors enclosing [lo/D,hi/D]. Jump over repeated mediant steps."""
    assert 0<lo<=hi<D
    a,b,c,d = 0,1,1,1
    while True:
        if (a+c)*D < (b+d)*lo:
            n = (b*lo-a*D-1)//(c*D-d*lo)
            assert n>=1
            a,b = a+n*c,b+n*d
        elif (a+c)*D > (b+d)*hi:
            n = (c*D-d*hi-1)//(b*hi-a*D)
            assert n>=1
            c,d = c+n*a,d+n*b
        else:
            assert b*c-a*d==1 and a*D<b*lo and d*hi<c*D
            assert lo*(b+d)<=(a+c)*D<=hi*(b+d)
            return a,b,c,d


def large():
    s,r,k,l = 485,306,8,11
    D = 2**s-3**r
    u = tuple(map(int,'11101111'))
    w = tuple(map(int,'11010110100'))
    C0,M,L,U,T,a = window(s,r,u,w)
    assert U<T<L+D and (M,a)==(186624,112487)
    assert (r<<s)<3*D*a
    count = count_completions(s,r,u,w)
    assert 2**434<count<2**435
    print('peak boundary class size',count)
    print('M, a, floor(1000 * normalized bounds):',
          M,a,1000*(T-U)//D,1000*(T-L)//D)
    # The proof above never uses the unknown middle.
    v = at_peak(word485())
    assert v[:k]==u and v[-l:]==w
    c = numerator(v)
    z = T-numerator(v[k:-l])
    assert M*z==a*D-c and 0<z<D and gcd(z,D)==gcd(c,D)
    print('floor(1000000 * normalized example):',10**6*z//D)
    for size in [20,30,40,65,100,120]:
        prefix,suffix = v[:size],v[-size:]
        _,_,low,high,target,_ = window(s,r,prefix,suffix)
        left,b,right,d = farey(target-high,target-low,D)
        nclasses = count_completions(s,r,prefix,suffix)
        print('each side, floor(log2 classes), Farey bounds and min denominator:',
              size,nclasses.bit_length()-1,(left,b,right,d),b+d)
        assert b+d <= D//gcd(c,D)


def small(limit=18):
    counts = Counter()
    total_cuts = 0
    for s in range(5,limit+1):
        for r in range(s//2+1,s):
            D = 2**s-3**r
            if D <= 0 or gcd(s,r)!=1:
                continue
            inv = pow(r,-1,s)
            theta = pow(2,inv,D)*pow(3,(1-r*inv)//s,D)%D
            by_q = Counter()
            for odd in paths(s,r):
                word = at_peak(tuple(int(i in odd) for i in range(s)))
                c = numerator(word)
                G = gcd(c,D)
                q = D//G
                by_q[q] += 1
                assert 0<3*c<(r<<s)
                if s<=13:
                    for z,t,j in cuts(word):
                        total_cuts += 1
                        assert D//gcd(z,D)==q//gcd(q,pow(theta,t,q)-1)
                passed = False
                for size in range(s+1):
                    for k in range(size+1):
                        l = size-k
                        C0,M,L,U,T,a = window(s,r,word[:k],word[s-l:])
                        V = numerator(word[k:s-l])
                        assert C0+M*V==c and L<=V<=U
                        assert M*(T-V)==a*D-c and gcd(T-V,D)==G
                        if T>U:
                            assert 0<T-V<D
                            _,b,_,d = farey(T-U,T-L,D)
                            assert b+d<=q
                            counts['total']+=1
                            counts['at_most_half']+=int(2*size<=s)
                            counts['at_least_one_hidden']+=int(size<s)
                            counts['at_most_four']+=int(size<=4)
                            passed = True
                            break
                    if passed:
                        break
                assert passed
            assert sum(by_q.values())*s==comb(s,r)
            assert all(3*D*n < (r<<s)*q for q,n in by_q.items())
    print(counts,'nonzero cuts checked through S=13:',total_cuts)


if __name__=='__main__':
    large()
    small()
