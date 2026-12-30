"""Part XXXIV. Exact checks for the sliding minimum and digit tests."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import log2
from verify_phase_bands import affine, EXAMPLES


def words(n):
    return (''.join(u) for u in product('01', repeat=n))


def minima():
    tests = 0
    for w in words(10):
        v = w+w
        curve = [F(3**v[:j].count('1'), 2**j) for j in range(21)]
        for width in (6, 8):
            for d in (1, 2, 3):
                if 2*d > width:
                    continue
                offsets = []
                for i in range(10):
                    j = min(range(i,i+width+1), key=curve.__getitem__)
                    offsets.append(j-i)
                for s in range(10):
                    pts = {t+offsets[(s+t)%10] for t in range(d)
                           if d <= offsets[(s+t)%10] <= width-d}
                    assert len(pts) <= 1
                for P in range(1,6):
                    counts = Counter(f%P for f in offsets if d <= f <= width-d)
                    assert max(counts.values(),default=0)*d <= 10*((d+P-1)//P)
                    tests += 1
    print("sliding estimates",tests)


def overlap():
    tests = 0
    for a in range(1,8):
        q = 3**a
        for den in (1,2,3,7):
            for num in range(2*den,2*den+50):
                # Compare the sum of (1-K*distance)_+ over units to phi(q)/K.
                value = sum(max(0,q*den-num*min(i,q-i))
                            for i in range(q) if i%3)
                assert value*num <= 2*(q//3)*q*den**2
                tests += 1
    print("overlap",tests)


def smooth():
    tests = 0
    for q in (3,9,27,81):
        P = 2*q//3
        for subset in ([0],list(range(0,q,2)),list(range(0,q,3)),
                       [0,1,q-1],list(range(q))):
            n = len(subset)
            dif = Counter((c-b)%q for c in subset for b in subset)
            for K in (2,3,4,7,10,19):
                value = 0
                for f in range(P):
                    u = pow(2,-f,q)
                    value += sum(K*m*max(0,q-K*min(u*j%q,-u*j%q))
                                 for j,m in dif.items())
                assert value <= P*q*(n*n+n*(K-1))
                tests += 1
    print("mean square tests",tests)


def concatenate():
    tests = 0
    for w in words(10):
        q,c = affine(w)
        left = F(c*pow(2,-10,q)%q,q)
        for r in range(1,10):
            p,t = affine(w[:r])
            _,z = affine(w[r:])
            right = F(t*pow(2,-10,p)%p,p) + F(z*pow(2,r-10,q)%q,q)
            assert (right-left)%1 == 0
            tests += 1
    print("splitting",tests)


def certificate():
    w,n = EXAMPLES[0]
    assert n == 47 and w[44:50] == '011000'
    assert w[50:] == '1100' and w[:50].count('1') == 32
    rho = F(3**32,2**50)
    V = n*F(2**54-3**34,3**34)
    assert (int(n*rho)+1,int((n+V)*rho)) == (78,83)
    assert all(rho < F(3**w[:i].count('1'),2**i)
               for i in range(44,53) if i!=50)
    sets = []
    for i in (23,30,37):
        p,c = affine(w[i:i+7])
        assert c//p == 1
        sets.append([u for u in words(7) if affine(u)[0] == p and affine(u)[1]//p==1])
    assert list(map(len,sets)) == [13,13,13]
    h = [w[i:50].count('1') for i in (23,30,37)]
    assert h == [15,10,6]

    def digits(y):
        return tuple(y//3**(j-2)%9 for j in h)

    table = defaultdict(list)
    holes, full = Counter(), set()
    for row in product(*sets):
        v = ''.join(row)+w[44:50]
        p,c = affine(v)
        assert p == 3**15
        y = (c*pow(2,-27,p))%p
        key = digits(y)
        gaps = (y//3**10%27,y//3**6%9,y//3**2%9)
        holes[gaps] += 1
        full.add((key,gaps))
        # Fill alternating selected and skipped ternary blocks, then use
        # only the already decoded suffix to recover the preceding word.
        suffix = w[44:50]
        _,t = affine(suffix)
        low = t*pow(2,-6,9)%9
        for j in (2,1,0):
            m,c0 = affine(suffix)
            b = 3**h[j]//m
            low += m*(gaps[j]+(b//9)*key[j])
            u = (2**(7+len(suffix))*low-128*c0)%(m*b)
            assert u%m == 0
            const = b+u//m  # all three published quotients equal 1
            residue = -const*pow(b,-1,128)%128
            decoded = ''
            for _ in range(7):
                bit = residue%2
                decoded += str(bit)
                residue = (3**bit*residue+bit)//2
            suffix = decoded+suffix
        assert low == y and suffix == v
        for j in range(3):
            m,b = affine(v[j*7:])
            assert key[j] == b*pow(2,j*7-27,m)%m//3**(h[j]-2)
        table[key].append(row)
    assert len(table) == 504
    assert len(holes) == 583 and len(full) == 2197
    def entropy(counts):
        return sum(x/2197*log2(2197/x) for x in counts)
    hd = entropy([len(lst) for lst in table.values()])
    he = entropy(holes.values())
    print("uniform example, entropies and mutual information",hd,he,log2(2197),hd+he-log2(2197))
    allowed = {digits(y) for y in range(78,84)}
    assert allowed == {(0,0,0),(0,0,1)} and not (allowed & table.keys())
    for j,count in enumerate([13,15,22]):
        matches = sum(len(rows) for key,rows in table.items()
                      if any(all(i==j or key[i]==z[i] for i in range(3))
                             for z in allowed))
        assert matches == count
    assert all(digits(y) not in table for y in range(243))
    assert digits(243) in table
    assert F(243,1)/rho - n > 100 and V < 4
    print("joint",len(table),sum(map(len,table.values())),digits(243),243/rho-n)


if __name__ == '__main__':
    minima()
    overlap()
    smooth()
    concatenate()
    certificate()
