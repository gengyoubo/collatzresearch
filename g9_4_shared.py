"""Exact checks of the shared-cut tensor for G9.4-shared.md."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt

from g9_3_angle import data
from g9_4_atg import partition


def cost(n):
    return 15*n//32 + 1 if n else 0


def labels(w, u):
    """A common codebook shared by all blocks. Shortest forward part per past."""
    s = len(w)
    ww = w*3
    groups = defaultdict(list)
    for t in range(s,2*s):
        groups[ww[t-u:t]].append(t)
    codes = [None]*s
    for tag, cuts in groups.items():
        for length in range(s-u+1):
            if len({ww[t:t+length] for t in cuts}) == len(cuts):
                break
        else:
            raise ValueError('nonprimitive word')
        for t in cuts:
            codes[t-s] = (tag, ww[t:t+length])
    assert len(set(codes)) == s
    return codes


def verify_slice(active, M):
    """Expand elementary tensors on past/future for both ends, scaled by M."""
    n = len(active)
    H, G = Counter(), Counter()
    seen = set()
    groups = defaultdict(list)
    for row, col in active:
        groups[row[0],col[0]].append((row[1],col[1]))
    terms = 0
    for (left,right), coords in groups.items():
        size = len(coords)
        keep = 15*size//16+1
        used = 0
        for i in range(0,keep,2):
            f,g = coords[i]
            # e_left tensor (e_f + e_f'/M) tensor e_right tensor (M e_g + M^2 e_g')
            rows, cols = [(f,Q(1))], [(g,M)]
            if i+1 < keep:
                f2,g2 = coords[i+1]
                rows.append((f2,Q(1,M)))
                cols.append((g2,M*M))
                G[(left,f),(right,g2)] = -M*M
            for ff,a in rows:
                for gg,b in cols:
                    row,col = (left,ff),(right,gg)
                    assert (row,col) not in seen
                    seen.add((row,col))
                    H[row,col] = a*b
            used += 1
        assert used == cost(size)
        terms += used
    assert all(v.denominator == 1 for v in H.values())
    assert all(v%(M*M) == 0 for v in G.values())
    target = set(active)
    err2 = sum((M*int(key in target)-H[key]-G[key])**2 for key in seen|target)
    assert 16*err2 < n*M*M
    assert cost(n) <= terms <= Q(15,32)*n+len(groups)
    return terms


def band_check(w, blocks):
    s,r = len(w),sum(w)
    g = gcd(s,r)
    m,step = s//g,r//g
    h = [-v//g for v in data(w)[2]]
    n = min(step,m-step)
    for bottom in (min(h), min(h)+1):
        top = bottom+m-1+n
        core = Counter()
        for key,entries in blocks.items():
            for o,e,_ in entries:
                if bottom <= h[(o+1)%s] <= top and bottom <= h[(e+1)%s] <= top:
                    assert bottom+step <= h[e] <= h[o] <= bottom+step+n-1
                    core[key] += 1
        assert len(core) <= g*n
        assert 4*sum(core.values()) <= (g*n)**2


def example(g):
    """One altered interval of copies of the mechanical word, in linear time."""
    m,r = 225,137
    assert gcd(m,r) == 1 and 2**m > 2**7*3**r and g%2 == 0
    base = [(i+1)*r//m-i*r//m for i in range(m)]
    w = base*g
    for k in range(1,g//2+1):
        t = k*m
        assert (w[t-1],w[t]) == (1,0)
        w[t-1],w[t] = 0,1
    h = lo = hi = 0
    ons, offs = [], []
    for i,x in enumerate(w):
        if h == r-m:
            (ons if x else offs).append(i)
        h += m*x-r
        lo,hi = min(lo,h),max(hi,h)
    assert (lo,hi,h) == (-m,0,0)
    assert len(ons) == len(offs) == g//2
    assert len({w[t-1] for t in ons+offs}) == 1
    assert all((i+1)%m == 0 for i in ons+offs)
    assert [(i+1)//m for i in offs] == list(range(1,g//2+1))
    sizes = {k:min(k,g-k) for k in range(1,g)}
    if g <= 100:
        assert Counter(((e-o)//m)%g for o in ons for e in offs) == sizes
    return sum(sizes.values()), sum(cost(n) for n in sizes.values()), Q(3*(m*g)**2,640000)


def estimates():
    assert Q(101,100)**225 > 9
    assert Q(101,100)+Q(100,101) < Q(2001,1000)
    for a,t in ((Q(1,225),0),(Q(1,256),Q(1,6000000))):
        core = Q(2001,1000)*(Q(15,128)*a*a+a/2**18)
        tail = Q(606,100)*t*(1+t)
        assert core+tail < Q(3,640000)
    for n in range(1,10001):
        q = isqrt(4*n-1)+1
        s = 15*n//16+1
        assert 4**q > 8*n and 15*n < 16*s <= 16*n and (s+1)//2 == cost(n)
        assert n-s+Q(s//2,4**q) < Q(n,16)


if __name__ == '__main__':
    estimates()
    totals = Counter()
    for s in range(2,11):
        for w in product((0,1),repeat=s):
            if any(w == w[t:]+w[:t] for t in range(1,s)):
                continue
            blocks = partition(w)
            band_check(w,blocks)
            totals['primitive'] += 1
            M = 2**(isqrt(4*s-1)+1)
            for u in sorted({1,s//2}):
                codes = labels(w,u)
                for entries in blocks.values():
                    terms = verify_slice([(codes[o],codes[e]) for o,e,_ in entries], M)
                    totals['slices'] += 1
                    totals['reduced'] += int(terms < len(entries))
    print(totals)
    for g in range(2,101,2):
        example(g)
    raw,shared,budget = example(5000)
    assert shared < budget < raw
    print(f"S=1125000, full={raw}, shared={shared}, budget={float(budget)}")
