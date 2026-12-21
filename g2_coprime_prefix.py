"""Exact arithmetic for G2-coprime-prefix.md. Run python -B g2_coprime_prefix.py."""

from collections import Counter
from math import comb, gcd
from g2_k_family import numerator
from g7_sparse_cuts import word485


def floor_sum(n, m, a, b):
    """Sum floor((a*i+b)/m) for 0 <= i < n, allowing signed a and b."""
    out = 0
    while True:
        A, a = divmod(a, m)
        B, b = divmod(b, m)
        out += A*n*(n-1)//2 + B*n
        n, b = divmod(a*n+b, m)
        if not n:
            return out
        m, a = a, m


def parameters(S, R):
    D = (1 << S)-3**R
    assert 0 < R < S and D > 0 and gcd(S, R) == 1
    return D, comb(S,R), R << S, 3*D  # B = b/e


def residue(prefix):
    M = 1 << len(prefix)
    return -numerator(prefix)*pow(3**prefix.count("1"), -1, M) % M


def representations(a, M, b, e, Q):
    """Count 0 < y < (b/e)q, y == a*q mod M, 1<=q<=Q, gcd(q,6)=1."""
    assert a % 2 and M % 2 == 0
    total = 0
    for j in (1, 5):
        n = (Q+6-j)//6
        total += floor_sum(n, M, 6*a, j*a)
        total -= floor_sum(n, M*e, 6*(a*e-b), j*(a*e-b))
    return total


def unique_fraction(prefix, b, e, Q):
    """At most one reduced fraction if B*Q^2 <= M. No factorization of D."""
    M, a = 1 << len(prefix), residue(prefix)
    count = representations(a, M, b, e, Q)
    assert e*M >= b*Q*Q or count <= 1
    if not count:
        return None
    low, high = 0, Q
    while high-low > 1:
        mid = (low+high)//2
        if representations(a, M, b, e, mid):
            high = mid
        else:
            low = mid
    y = (a*high) % M
    assert 0 < y*e < b*high and gcd(y, high) == 1
    return y, high


def itinerary(y, q, t):
    w = []
    for _ in range(t):
        bit = y % 2
        w.append(str(bit))
        y = (3*y+q)//2 if bit else y//2
    return "".join(w), y


def canonical(w):
    # The heights at proper cuts are distinct for coprime parameters.
    S, R = len(w), w.count("1")
    h = best = pos = 0
    for i, bit in enumerate(w):
        h += R-S*int(bit)
        if h > best:
            best, pos = h, i+1
    return w[pos:]+w[:pos]


def intervals(S, R):
    # Lower and upper normalized numerators after j ones in a prefix of length t.
    top = [0]*(R+1)
    for j in range(R-1,-1,-1):
        top[j] = top[j+1] + (3**(R-1-j) << (j*S//R))
    def bounds(t, j):
        return ((3**(R-j)-2**(R-j)) << t), top[j]
    return bounds


def integer_screen(S, R, lengths):
    D, _, b, e = parameters(S,R)
    assert (1 << (S*R)) < 2*3**(R*R)
    bounds = intervals(S,R)
    hits, prefixes = Counter(), {t:set() for t in lengths}
    for m in range(3, (b-1)//e+1, 2):
        if m%3 == 0:
            continue
        y, j, c, bits = m, 0, 0, 0
        for t in range(1, max(lengths)+1):
            if y%2:
                j += 1
                c = 3*c+(1 << (t-1))
                bits += 1 << (t-1)
                y = (3*y+1)//2
            else:
                y //= 2
            if y <= m or j*S <= t*R or j > R or t-j > S-R:
                break
            if t in prefixes:
                lo, hi = bounds(t,j)
                if lo <= D*m-c*3**(R-j) <= hi:
                    hits[t] += 1
                    prefixes[t].add(bits)
    print("S,R", (S,R), "integer candidates (t,points,prefixes)",
          [(t,hits[t],len(prefixes[t])) for t in lengths])
    return hits


def completions(S, R, prefix):
    j = prefix.count("1")
    dp = {j:1}
    for t in range(len(prefix)+1,S+1):
        nxt = Counter()
        for k,count in dp.items():
            for v in (k,k+1):
                if S*v >= R*t and v <= R and t-v <= S-R:
                    nxt[v] += count
        dp = nxt
    return dp[R]


def prefix_count(S, R, length):
    dp = {0:1}
    for t in range(1,length+1):
        nxt = Counter()
        for j,count in dp.items():
            for k in (j,j+1):
                if S*k > R*t:
                    nxt[k] += count
        dp = nxt
    return sum(dp.values())


def max_completions(S,R,t):
    dp = {R:1}
    for k in range(S-1,t-1,-1):
        dp = {j:dp.get(j,0)+dp.get(j+1,0)
              for j in range(k*R//S+1,min(k,R)+1)}
    return max(dp.values())


def case485():
    w = canonical("".join(map(str, word485())))
    S, R = len(w), w.count("1")
    D, N, b, e = parameters(S,R)
    Q = (D-1)//N
    t = ((b*Q**2-1)//e).bit_length()
    print("S,R,Q,t", S,R,Q,t)
    u = w[:52]
    assert representations(residue(u),1<<52,b,e,Q) == 1
    y,q = unique_fraction(u,b,e,Q)
    assert D%q != 0 and (y,q) == (8113491029,146659)
    print("prefix",u,"y,q,D%q",y,q,D%q,
          "floor(log2 classes)",completions(S,R,u).bit_length()-1)
    for k in range(1,t+1):
        a, M = residue(w[:k]), 1 << k
        if not representations(a,M,b,e,Q):
            count = completions(S,R,w[:k])
            print("first certificate", k, w[:k], "a", a,
                  "floor(log2 classes)", count.bit_length()-1)
            assert D//gcd(D,numerator(w)) > Q
            break
    else:
        raise AssertionError("expected an empty interval")
    for t in (80,90,100):
        # Sum over candidate q and upper bound the suffix count.
        L = ((b*Q-1)//e).bit_length()
        assert t >= L
        possible_q = (Q+5)//6+(Q+1)//6
        bad = possible_q*prefix_count(S,R,L)
        bad *= max_completions(S,R,t)
        print("t, L, undetected fraction at most 2^",t,L, -(N//(S*bad)).bit_length()+1)
        assert bad*S < N


def check_denominator(S,R,q,k=17,verbose=True):
    """Sieve all numerator lifts by a prefix, stopping on first failed height."""
    D,_,b,e = parameters(S,R)
    assert D%q == 0 and 0<k<S
    limit = (b*q-1)//e
    M = 1 << k
    lifts = closed = 0
    last = 0
    deepest = 0
    for a in range(1,min(limit+1,M),2):
        y,j = a,0
        for t in range(1,k+1):
            if y%2:
                y = (3*y+q)//2
                j += 1
            else:
                y //= 2
            if S*j <= R*t:
                break
        else:
            scale = 3**j
            for x in range(a,limit+1,M):
                if gcd(x,3*q) != 1:
                    continue
                lifts += 1
                z = y+((x-a) >> k)*scale
                h = S*j-R*k
                for t in range(k+1,S):
                    if z%2:
                        z = (3*z+q)//2
                        h += S-R
                    else:
                        z //= 2
                        h -= R
                    if h <= 0:
                        if t>last:
                            last,deepest = t,x
                        break
                else:
                    if z%2:
                        z = (3*z+q)//2
                        h += S-R
                    else:
                        z //= 2
                        h -= R
                    if h == 0 and z == x:
                        closed += 1
                    last = S
    if verbose:
        print("q, candidates at k, last check, witness, closed", q,lifts,last,deepest,closed)
    return closed


def complete485():
    S,R = 485,306
    D,N,b,e = parameters(S,R)
    qs = [q for q in range(1,(D-1)//N+1,2) if D%q==0]
    assert qs == [1,929]
    for q in qs:
        assert check_denominator(S,R,q) == 0


def critical_range(end=220):
    tested = pairs = cases = extra = 0
    for R in range(2,end+1):
        S = (3**R).bit_length()
        if gcd(S,R)!=1:
            continue
        pairs += 1
        D,N,b,e = parameters(S,R)
        Q = (D-1)//N
        if not Q:
            extra += 1
            if check_denominator(S,R,1,min(S-1,12),False):
                raise AssertionError((S,R,1))
        for q in range(1,Q+1,2):
            if D%q:
                continue
            cases += 1
            limit = (b*q-1)//e
            tested += limit
            k = min(S-1,17,max(1,limit.bit_length()-3))
            if check_denominator(S,R,q,k,False):
                raise AssertionError((S,R,q))
    print("critical R <=",end,"pairs, denominator cases, sum of limits",pairs,cases,tested)
    print("additional integer checks for D <= N",extra)


def small_checks():
    tests = calls = 0
    for M in (2,4,8,16,32,64):
        for a in range(1,M,2):
            for b,e in ((1,9),(5,7),(14,3),(95,2)):
                for Q in (1,7,18,45):
                    result = representations(a,M,b,e,Q)
                    direct = sum(1 for q in range(1,Q+1) if gcd(q,6)==1
                                 for _ in range(a*q % M, (b*q+e-1)//e, M))
                    assert result == direct
                    tests += 1
    for S in range(3,16):
        for z in range(1,1 << S):
            w = format(z, f"0{S}b")
            R = w.count("1")
            if gcd(S,R)!=1 or 3**R >= 1 << S or canonical(w)!=w:
                continue
            D,N,b,e = parameters(S,R)
            c = numerator(w)
            G = gcd(c,D)
            x,q = c//G,D//G
            assert x*e < b*q
            # A periodic extension also gives valid test cases when k>S.
            k = max(1, ((b*q*q-1)//e).bit_length())
            v = (w*((k+S-1)//S))[:k]
            assert unique_fraction(v,b,e,q) == (x,q)
            assert itinerary(x,q,S) == (w,x)
            calls += 1
    print("floor sums and rational reconstructions", tests,calls)


if __name__ == "__main__":
    small_checks()
    assert integer_screen(27,17,(8,10,12,13,14,16,20,22,23))[23] == 0
    hits = integer_screen(485,306,(17,20,25,30,40,50,60,80,100,128,129))
    assert (hits[17],hits[128],hits[129]) == (1473,1,0)
    case485()
    complete485()
    critical_range()
