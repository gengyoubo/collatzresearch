"""Part XXXV. Exact digit and sumset checks. Logs are used only for display."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, log2
from verify_phase_bands import affine, EXAMPLES, residue


def crt_data():
    checked = 0
    classes = {}
    for w in map(''.join,product('01',repeat=9)):
        for f in range(len(w)):
            v,u = w[:f],w[f:]
            q,c = affine(v)
            n = v.count('1')
            m,t = affine(u)
            d = 2**len(u)
            low = -t*pow(m,-1,d)%d
            high = c*pow(2,-f,q)%q
            x = low+d*((high-low)*pow(d,-1,q)%q)
            label = f,n,c//q,x
            assert label not in classes
            classes[label] = w
            assert x%q == high and x%d == low
            pos = [f-i for i in range(f-1,-1,-1) if v[i]=='1']
            running = 0
            for j,s in enumerate(pos):
                assert (high//3**j - running//3**j - (-1)**s)%3 == 0
                running += 3**j*pow(2,-s,q)
            assert running%q==high
            value = x
            for bit in u:
                assert value%2 == int(bit)
                value = (3**int(bit)*value+int(bit))//2
            checked += 1
    print('CRT words and cuts',checked)


def kl_chain():
    # A posteriori cut, total probability products instead of logarithms.
    # Fixed-weight ensemble, each word occurs once. G is a function of W.
    rows = defaultdict(list)
    L,R = 12,8
    p = F(R,L)
    for w in map(''.join,product('01',repeat=L)):
        if w.count('1')!=R:
            continue
        f = min(range(L),key=lambda j:F(3**w[:j].count('1'),2**j))
        q,c = affine(w[:f])
        last = f
        gaps = []
        for j in range(f-1,-1,-1):
            if w[j]=='1':
                gaps.append(last-j)
                last=j
        rows[f,len(gaps),c//q].append((tuple(map(int,w[f:]))+tuple(gaps),last))
    count = sum(map(len,rows.values()))
    left = right = F(1)
    for (f,_,_),values in rows.items():
        arity = len(values[0][0])
        prefixes = [Counter(w[:i] for w,_ in values) for i in range(arity+1)]
        for record,leading in values:
            assert prefixes[-1][record]==1
            ratio = F(1)
            for i,a in enumerate(record):
                freq = F(prefixes[i+1][record[:i+1]],prefixes[i][record[:i]])
                ref = (p if a else 1-p) if i<L-f else p*(1-p)**(a-1)
                ratio *= freq/ref
            left *= ratio
            # KL to iid, the public label, and the omitted zero string.
            right *= (1-p)**leading/(len(values)*p**R*(1-p)**(L-R))
    assert left==right and left>=1
    print('KL chain',count,'words',len(rows),'public cells')


def digit_tests():
    tested = 0
    # Integer form of Fourier attenuation under a two-point convolution.
    def norm(v):
        a,b,c = v
        return a*a+b*b+c*c-a*b-a*c-b*c
    for total in range(1,15):
        for a in range(total+1):
            for b in range(total+1-a):
                v = (a,b,total-a-b)
                for u in range(1,10):
                    t = 10-u
                    y = [u*v[i]+t*v[i-1] for i in range(3)]
                    assert norm(y)==norm(v)*(100-3*u*t)
                    assert sum((v[i]-v[i-1])**2 for i in range(3))==2*norm(v)
                    tested += 1
    print('three-point convolution',tested)
    # Check conditional fibers of every tested homomorphism.
    tested = 0
    for sizes in ((1,1,1),(2,1,2),(1,3,1)):
        mod = 3**max(sizes)
        B = list(product(*(range(3**k) for k in sizes)))
        for coeff in product(range(3),repeat=3):
            weights = [a*(mod//(3**m)) for a,m in zip(coeff,sizes)]
            label = lambda x:sum(a*b for a,b in zip(x,weights))%mod
            labels = set(map(label,B))
            pivots = 1
            for i,n in enumerate(sizes):
                fibers = defaultdict(set)
                for x in B:
                    fibers[label(x),x[:i]].add(x[i])
                stride = gcd(3**n,*fibers[0,(0,)*i])
                pivots *= stride
                for values in fibers.values():
                    assert values==set(range(min(values)%stride,3**n,stride))
            assert pivots==len(labels)
            tested += 1
    print('homomorphisms',tested)


def finite():
    w,N = EXAMPLES[1]
    assert (N,len(w),w.count('1')) == (47,54,34)
    rho = [F(3**w[:j].count('1'),2**j) for j in range(55)]
    V = F(N*(2**54-3**34),3**34)
    # Last two past bits 10 and an odd current input.
    indices = sorted([j for j in range(2,50) if w[j-2:j+1]=='101'],key=rho.__getitem__)[:8]
    assert indices == [7,10,5,35,25,44,28,23]
    z=[]
    for j in indices:
        x = residue(w,j,5,1)
        lo = int(N*rho[j])+1
        hi = int((N+V)*rho[j])
        assert 0 <= hi-lo <= 18
        z.append((x-lo)%96)
        print(j,w[j-2:j+5],x,lo,hi,z[-1])
    assert z==[1,26,2,46,54,15,49,71]
    diffs = lambda xs:Counter((a-b)%96 for a in xs for b in xs)
    C = diffs(z)
    assert Counter(C.values())=={1:42,2:7,8:1}
    assert len(C)==50 and len(diffs(range(19)))==37 and len(diffs(range(25)))==49
    assert 2**346>37**64
    assert max(rho[j] for j in indices)==F(43046721,8388608)
    assert 25/rho[23] > V
    assert all(max((x-shift)%96 for x in z)>24 for shift in range(96))
    print('lower and budget',25/rho[23],V)


def coefficients():
    p=1/log2(3)
    a=1/(2-p)
    h=lambda z:-z*log2(z)-(1-z)*log2(1-z)
    for t in (1,2,3,4,6,10):
        k=min((1-a*(1-a))**(t-1),3*(1-3*a*(1-a))**(t-1))
        print(t,h((1-(1-2*p)**t)/2),1-k*(1-h(p)))


if __name__=='__main__':
    crt_data()
    kl_chain()
    digit_tests()
    finite()
    coefficients()
