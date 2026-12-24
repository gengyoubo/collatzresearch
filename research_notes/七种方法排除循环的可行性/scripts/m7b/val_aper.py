import sys, math, random
from math import gcd
from collections import Counter, defaultdict

def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d, s = n-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def rho(n):
    if n % 2 == 0: return 2
    while True:
        c = random.randrange(1,n); f = lambda x:(x*x+c)%n
        x=y=random.randrange(2,n); d=1
        while d==1:
            x=f(x); y=f(f(y)); d=gcd(abs(x-y),n)
        if d!=n: return d

def factor(n, out=None):
    n = abs(n)
    if out is None: out = Counter()
    if n == 1: return out
    if is_prime(n): out[n]+=1; return out
    for p in range(2,1000):
        if n % p == 0:
            while n % p == 0: out[p]+=1; n//=p
            return factor(n,out)
    d = rho(n); factor(d,out); factor(n//d,out); return out

def words(S,K):
    # s_0=0 < s_1 < ... < s_{K-1} <= S-1 ; yields (tuple s) and C via Horner
    def rec(i, last, C, ss):
        if i == K:
            yield ss, C; return
        for s in range(last+1, S-(K-1-i)):
            yield from rec(i+1, s, 3*C + (1<<s), ss+(s,))
    yield from rec(1, 0, 1, (0,))

LOG23 = math.log2(3)
# primitive divisor: p | D(S,K) and p not dividing D(s,k) for any (s,k)!=(S,K), s<=S, k<=K, s,k>=1
def Dval(s,k,a=3): return (1<<s) - a**k

def primitive_primes(S,K,fac):
    res=[]
    for p in fac:
        prim=True
        for s in range(1,S+1):
            for k in range(1,K+1):
                if (s,k)==(S,K): continue
                if Dval(s,k) % p == 0: prim=False; break
            if not prim: break
        if prim: res.append(p)
    return res

def main(SMAX):
    tot = Counter()
    hard_examples = []
    fail_largest = []; fail_primitive=[]; fail_maxpp=[]; fail_cyclo=[]
    for S in range(2, SMAX+1):
        for K in range(1, S):
            D = Dval(S,K)
            if D <= 0: continue
            if S==2 and K==1: continue  # trivial cycle
            fac = factor(D)
            P = max(fac) if fac else None
            prim = primitive_primes(S,K,fac)
            maxpp = max(fac, key=lambda p: p**fac[p]) if fac else None
            g = gcd(S,K)
            D1 = Dval(S//g, K//g) if g>1 else None
            for ss, C in words(S,K):
                us=tuple(b-a for a,b in zip(ss,ss[1:]+(S,)))
                if any(K%q==0 and us==us[:q]*(K//q) for q in range(1,K)): tot["periodic_skipped"]+=1; continue
                tot['words'] += 1
                if D == 1:
                    tot['D=1'] += 1; continue
                wit = [p for p in fac if C % (p**fac[p]) != 0]
                assert wit, ("CYCLE?!", S, K, ss)
                tot['nwit=%d'%min(len(wit),5)] += 1
                if len(wit)==1 and len(fac)>1:
                    tot['unique_witness_composite'] += 1
                    if len(hard_examples)<40: hard_examples.append((S,K,ss,dict(fac),wit[0],P))
                if P not in wit:
                    tot['fail_largest'] += 1
                    if len(fail_largest)<15: fail_largest.append((S,K,ss,dict(fac),wit))
                if prim:
                    tot['has_prim'] += 1
                    if not any(p in wit for p in prim):
                        tot['fail_primitive'] += 1
                        if len(fail_primitive)<15: fail_primitive.append((S,K,ss,dict(fac),prim,wit))
                else:
                    tot['no_prim'] += 1
                if maxpp not in wit:
                    tot['fail_maxpp'] += 1
                    if len(fail_maxpp)<10: fail_maxpp.append((S,K,ss,dict(fac),wit))
                if g>1 and abs(D1)>1:
                    tot['cyclo_words'] += 1
                    if C % D1 == 0:
                        tot['fail_cyclo_D1'] += 1
                        if len(fail_cyclo)<10: fail_cyclo.append((S,K,ss,D1))
                # smallest-prime check
                if min(fac) not in wit: tot['fail_smallest'] += 1
    for k,v in sorted(tot.items()): print(k, v)
    print('\n-- fail_largest examples (S,K,s,fac,witnesses)')
    for e in fail_largest: print(e)
    print('\n-- fail_primitive examples')
    for e in fail_primitive: print(e)
    print('\n-- fail_maxpp examples')
    for e in fail_maxpp: print(e)
    print('\n-- cyclo D1|C examples')
    for e in fail_cyclo: print(e)
    print('\n-- unique witness (composite D) examples: S,K,s,fac,witness,P')
    for e in hard_examples[:25]: print(e)

if __name__ == '__main__':
    main(int(sys.argv[1]))
