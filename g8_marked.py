"""Finite checks of the algebra in G8-abc.md, without assuming an abc theorem."""
from math import comb, gcd, prod
from itertools import combinations


def three_cuts(limit=13):
    """Use the integer 3x+q lift of each rational orbit to check the jet identity."""
    rows = 0
    for S in range(3,limit+1):
        for R in range(2,S):
            D = 2**S-3**R
            if D <= 0:
                break
            for pos in combinations(range(S),R):
                if pos[0]:
                    continue
                cuts = []
                points = []
                for i in range(3):
                    shift = pos[i%R]
                    indices = sorted((p-shift)%S for p in pos)
                    c = sum((1<<p)*3**(R-1-j) for j,p in enumerate(indices))
                    q = D//gcd(D,c)
                    x = c*q//D
                    points.append(x)
                    coeff = [x] + [q<<p for p in indices]
                    cuts.append([sum(z*comb(R-j,h)*3**(R-j-h)
                                     for j,z in enumerate(coeff) if R-j>=h)
                                 for h in range(1, min(R+1,5)+1)])
                a = 2**pos[1]
                b = 2**((pos[2] if R>2 else S)-pos[1])
                H = -R*3**(R-1)
                U,V,W = (seq[1] for seq in cuts)
                assert a*b*W-6*a*V+9*U == points[0]*D+q*H
                assert gcd(D,U,V,W) == gcd(D,U,cuts[0][0]+points[0]*H,q*H)
                for h in range(1,len(cuts[0])+1):
                    common = gcd(D,*(z for seq in cuts for z in seq[:h]))
                    predicted = gcd(D,*cuts[0][:h],*(comb(R,j) for j in range(1,h)))
                    assert common == predicted
                    rows += 1
    print("three-cut jet comparisons",rows)


def derivative_windows(limit=14):
    count = 0
    for S in range(3,limit+1):
        for R in range(2,S):
            D = 2**S-3**R
            if D <= 0:
                break
            for tail in combinations(range(1,S),R-1):
                pos = (0,)+tail
                c = sum((1<<p)*3**(R-1-j) for j,p in enumerate(pos))
                G = gcd(D,c)
                if G == 1:
                    continue
                levels = []
                deriv, x = [], []
                for i in range(R):
                    rel = sorted((p-pos[i])%S for p in pos)
                    slope = sum((R-1-j)*(1<<p)*3**(R-2-j)
                                for j,p in enumerate(rel[:-1]))
                    g = gcd(G,slope)
                    levels.append(g//gcd(g,R))
                    deriv.append(slope)
                    x.append(sum((1<<p)*3**(R-1-j) for j,p in enumerate(rel))//G)
                K = gcd(G,(D//G)*deriv[0]+R*3**(R-1)*x[0])
                for i in range(R):
                    assert K == gcd(G,(D//G)*deriv[i]+R*3**(R-1)*x[i])
                    cu = 0
                    for k in range(1,R):
                        cu = 3*cu + (1 << ((pos[(i+k-1)%R]-pos[i])%S))
                        assert cu%gcd(levels[i],levels[(i+k)%R]) == 0
                        j = (i+k)%R
                        assert gcd(G,x[i]*deriv[j]-x[j]*deriv[i]) == K*gcd(G//K,cu)
                        count += 1
                for h in range(1,R+1):
                    assert prod(levels)**h <= G**R*3**(S*h*(h*h-1)//6)
    print("derivative pairs with G>1",count)


def trajectory(n, length):
    xs = [n]
    for _ in range(length):
        n = (3*n+1)//2 if n%2 else n//2
        xs.append(n)
    return xs


def forms(w, bits, e, selected):
    # 2^j w_j = a_j w_0 + c_j
    a, c = 1, 0
    prev = []
    for j, (b, t, mark) in enumerate(zip(bits, e, selected)):
        assert (w[j]<<j) == a*w[0] + c
        assert 2*w[j+1] == 3**b*w[j]+t and mark == bool(t%2)
        if mark:
            for i, d, f in prev:
                det = d*c - a*f
                assert det % (2<<i) == (1<<i)
            prev.append((j,a,c))
        a, c = 3**b*a, 3**b*c+(t<<j)
    return len(prev)


def g7(xs):
    odd = [(i,n) for i,n in enumerate(xs) if n%2]
    h = [3*n+1 for i,n in odd]
    b = prod(h)
    j = len(xs)*b - 2*sum(n*(b//m) for (i,n),m in zip(odd,h))
    g = gcd(j,b)
    g //= g & -g
    budget = 1
    for k,(i,x) in enumerate(odd):
        for l,(r,y) in enumerate(odd[:k]):
            p = gcd(h[k],h[l])
            p //= p & -p
            assert p <= 3**(i-r)-2**(i-r)
            budget *= p*p
    assert budget%g == 0


def run(limit=4096, L=12):
    shifts = [(1,1),(3,2),(5,3),(8,5),(12,7),(19,12)]
    count = 0
    words = set()
    for n in range(1,limit+1):
        x = trajectory(n, L+max(u for u,v in shifts))
        b = [z%2 for z in x]
        words.add(tuple(b[:L]))
        z = [x[i]+1-b[i] for i in range(L+1)]
        e = [1+2*b[i]-2*b[i+1] for i in range(L)]
        assert forms(z,b,e,[True]*L)==L
        g7(x[:L])
        for u,v in shifts:
            d = [v-sum(b[i:i+u]) for i in range(L+1)]
            K = max(0,-d[0])+L
            w = [3**(K+d[i])*x[i+u]-3**K*x[i] for i in range(L+1)]
            e = [3**(K+d[i+1])*b[i+u]-3**K*b[i] for i in range(L)]
            marks = [b[i]!=b[i+u] for i in range(L)]
            count += forms(w,b,e,marks)
            for i in range(L+1):
                m = 3**max(d[i],0)*x[i+u]-3**max(-d[i],0)*x[i]
                assert w[i] == 3**(K-max(-d[i],0))*m
    assert len(words)==2**L
    print("prefixes",len(words),"G7 windows",limit,"shift windows",limit*len(shifts),
          "mismatch incidences",count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
    three_cuts()
    derivative_windows()
