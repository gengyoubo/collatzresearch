"""Exact checks for G2-suffix.md. Run python -B g2_suffix.py."""

from itertools import combinations
from math import gcd

from g2_coprime_prefix import intervals, itinerary, numerator, parameters


def inverse_blocks(h=12):
    """Over all units mod 3^(i+1), minimize the sum of i positive inverse gaps."""
    rows = [bytearray(3)]
    mod = 3
    worst = []
    for i in range(1,h+1):
        costs = bytearray(3*mod)
        prev = rows[-1]
        for r in range(1,3*mod):
            if r%3 == 0:
                continue
            a = 1 if r%3 == 2 else 2
            z = ((r << a)-1)//3
            best = 4*i+1
            while a<best:
                if z%3:
                    best = min(best,a+prev[z%mod])
                z = (4*z+1)%mod
                a += 2
            assert best <= 4*i
            costs[r] = best
        rows.append(costs)
        worst.append(max(costs))
        mod *= 3
    return rows,worst


def backward_positions(S,R,y,k,C,rows):
    """Construct distances from the end, for the target unit y modulo 3^k."""
    assert y%3 and k%12==0 and S<2*R
    d,dist = 0,[]
    for start in range(0,k,12):
        pad = max(0,C+12+(S*start+R-1)//R-d)
        d += pad
        y <<= pad
        for j in range(12,0,-1):
            best = rows[j][y%3**(j+1)]
            for a in range(1,best+1):
                z,r = divmod((y<<a)-1,3)
                if not r and z%3 and a+rows[j-1][z%3**j]==best:
                    y = z
                    d += a
                    dist.append(d)
                    break
            else:
                raise AssertionError("no minimizing gap")
    assert all((v-C)*R>=S*i for i,v in enumerate(dist,1))
    assert d<=C+12+29*(k//12)
    return dist


def candidate(S,R,t,y):
    w,z = itinerary(y,1,t)
    assert all(S*w[:i].count("1")>R*i for i in range(1,t+1))
    j = w.count("1")
    E = (y << (S-t))-3**(R-j)*z
    lo,hi = intervals(S,R)(t,j)
    return j,E,lo>>t,hi>>t


def decode(S,R,t,j,value):
    """Check every remaining height and the exact terminal numerator."""
    n = R-j
    power = 3**n
    for pos in range(t,S):
        if value & 1:
            if n==0:
                return False
            n -= 1
            power //= 3
            value -= power
            if value<0:
                return False
        if pos+1<S and S*(R-n)<=R*(pos+1):
            return False
        value //= 2
    return n==0 and value==0


def hits(S,R,t,y,k):
    j,E,lo,hi = candidate(S,R,t,y)
    M = 3**k
    return [v for v in range(lo+(E-lo)%M,hi+1,M) if decode(S,R,t,j,v)]


def reverse_levels(S,R,t,y):
    """Size of each backward frontier, discarding states that cannot go deeper."""
    j,_,_,_ = candidate(S,R,t,y)
    n = R-j
    zeros = S-t-n
    active = {(0,y)}
    levels = []
    for i in range(1,n+1):
        nxt = set()
        lower = (S*i+R-1)//R
        for d,z in active:
            for pos in range(max(d+1,lower),zeros+i+1):
                p,r = divmod((z << (pos-d))-1,3)
                if not r:
                    nxt.add((pos,p))
        active = {(d,p) for d,p in nxt if p%3}
        levels.append((len(nxt),len(active)))
        if not nxt:
            break
    return levels


def reverse_examples():
    for S,R,t,y,depth in [(27,17,0,71,8),(65,41,0,703,32),(65,41,11,703,29),(59,37,0,23,37)]:
        levels = reverse_levels(S,R,t,y)
        assert len(levels)==depth and bool(levels[-1][0])==(y==23)
        print("reverse S,R,t,y; layers, last state counts",S,R,t,y,len(levels),levels[-3:])
    for S,R in [(27,17),(65,41)]:
        D,N,b,e = parameters(S,R)
        lo,hi = intervals(S,R)(0,0)
        total,full,endpoints = 0,[],[]
        for y in range(5,(b-1)//e+1,2):
            if y%3 and lo<=D*y<=hi:
                total += 1
                levels = reverse_levels(S,R,0,y)
                if levels[-1][0]:
                    full.append(y)
                else:
                    endpoints.append(len(levels))
        print("reverse all",S,R,total,"surviving",full,"latest rejection",max(endpoints))
        assert not full and (total,max(endpoints))=={27:(27,15),65:(260,37)}[S]


def verify_lifts():
    for S,R,t,y,k in ((27,17,0,71,7),(27,17,22,71,2),(65,41,11,703,28),
                      (65,41,14,703,28),(59,37,0,23,37)):
        j,E,lo,hi = candidate(S,R,t,y)
        assert lo<=E<=hi and not decode(S,R,t,j,E)
        vals = hits(S,R,t,y,k)
        print("S,R,t,y,k, hits and hits at k+1", S,R,t,y,k,len(vals),len(hits(S,R,t,y,k+1)))
        if (S,t)==(27,22):
            assert E==13 and not vals and hits(S,R,t,y,1)
        else:
            assert vals
        if (S,t) in ((27,0),(65,11),(65,14)):
            assert not hits(S,R,t,y,k+1)
    w,z = itinerary(27,1,59)
    assert z==23 and w.count("1")==37
    assert all(59*w[:i].count("1")>37*i for i in range(1,59))
    D = (1 << 59)-3**37
    assert numerator(w)-23*D == -4*3**37
    print("false ternary hit",w)


def check_joint(rows):
    S,R = 485,306
    D,_,b,e = parameters(S,R)
    t = ((b-1)//e).bit_length()
    C,k = R.bit_length(),12*(R//40)
    count = tested = 0
    for y in range((1 << (t-6))+1,3 << (t-6),2):
        if y%3==0:
            continue
        w,_ = itinerary(y,1,t)
        if any(S*w[:i].count("1")<=R*i for i in range(1,t+1)):
            continue
        j = w.count("1")
        dist = backward_positions(S,R,y,k,C,rows)
        prev = S-dist[-1]
        tail = [S-d for d in reversed(dist)]
        low = list(range(t,t+R-j-k))+tail
        high = [min(i*S//R,prev-(R-k-i)) for i in range(j,R-k)]+tail
        nums = []
        for positions in (low,high):
            assert positions[0]>=t and all(x<z for x,z in zip(positions,positions[1:]))
            assert all(x*R<i*S for i,x in enumerate(positions,j))
            c = numerator(w)*3**(R-j)+sum(3**(R-1-i)<<x for i,x in enumerate(positions,j))
            assert (c-y*D)%3**k==0
            nums.append(c)
        tested += 1
        count += int(nums[0]<y*D<nums[1])
    print("bracketing examples S,R,t,k,tested,count", S,R,t,k,tested,count)
    assert (tested,count)==(81,77)


def check_decoder():
    cases = 0
    for S in range(5,14):
        for R in range(S//2+1,S):
            if gcd(S,R)>1 or 3**R>=1<<S:
                continue
            D,_,b,e = parameters(S,R)
            for y in range(1,(b-1)//e+1,2):
                if y%3==0:
                    continue
                w,z = itinerary(y,1,S)
                good = z==y and w.count("1")==R and all(
                    S*w[:i].count("1")>R*i for i in range(1,S))
                for t in range(S):
                    if t and S*w[:t].count("1")<=R*t:
                        break
                    if w[:t].count("1")>R:
                        break
                    j,E,lo,hi = candidate(S,R,t,y)
                    values = {sum(3**(R-j-1-i)<<a for i,a in enumerate(v))
                              for v in combinations(range(S-t),R-j)
                              if all(R*(t+a)<=S*(j+i) for i,a in enumerate(v))}
                    assert (E in values)==good==decode(S,R,t,j,E)
                    for k in range(1,4):
                        assert set(hits(S,R,t,y,k))=={x for x in values if (x-E)%3**k==0}
                    for k,(total,_) in enumerate(reverse_levels(S,R,t,y),1):
                        assert bool(total)==bool(hits(S,R,t,y,k))
                    cases+=1
    print("decoder cases",cases)


if __name__=="__main__":
    check_decoder()
    verify_lifts()
    reverse_examples()
    rows,costs = inverse_blocks()
    print("worst inverse costs",costs)
    assert costs==[4,7,10,12,14,17,19,21,23,25,27,29]
    check_joint(rows)
