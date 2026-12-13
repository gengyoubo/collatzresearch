"""Enumerate compressed three-carry patterns using only integers.

An entry (i,j,h,v,t,w) means carries -1,i,j at positions 0,h,t and
counts v,w of ones on (0,h],(0,t].  Zero-first free blocks give a
witness for the remainder inequalities, NOT for the numerator congruence.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import product
from g8_small_gap import orbit

def admissible(S,R,h,v,t,w,i,j,D,P):
    # Existence of event bits and intervening counts.
    if not (0<h<t<S and int(i>0)<=v<=h and
            1<=w-v<=t-h and 0<=R-w<=S-t):
        return False
    # 3^b0 r0, 2 r_(h+1), 2 r_(t+1) respectively. Use shifts, not floats.
    a = P[R] - ((i*P[R-v])<<h) - ((j*P[R-w])<<t)
    if not 0<a<D:
        return False
    b = (P[v]<<(S-h)) - (i<<S) - ((j*P[R-w+v])<<(t-h))
    if i<0:
        if not D<b<2*D:
            return False
    elif not 0<b<(3-i)*D:
        return False
    z = P[w] - ((i*P[w-v])<<h) - (j<<t)
    return 0 < (z<<(S-t)) < (3-j)*D


def patterns(S,R):
    P=[1]
    for _ in range(R):
        P.append(3*P[-1])
    D=(1<<S)-P[R]
    assert 0<D<P[R]
    # Use 1-B/C <= 1-epsilon, epsilon = D/3^R.
    # Enlarge both target intervals to [(1-B/C)*H,H].
    # A pattern of two negatives and one positive uses 1-epsilon.
    # For two positives, 1/(1+2*eta) >= 1-2*epsilon.
    C=1<<60
    B=(2*D*C+P[R]-1)//P[R]
    if B>=C:
        # Need an outward lower bound for both cases in the wide band.
        B=max(C//2,(D*C+P[R]-1)//P[R])
    assert 0<B<C
    F=[x.bit_length()-1 for x in P]
    # Each mantissa is truncated downward; equal rounded keys are retained.
    data=sorted(((C<<F[i])//P[i], i) for i in range(R+1))
    keys=[m for m,_ in data]

    def below(a,b):
        """Cover all (p,n) with (1-B/C)*a/b < 2^p/3^n < a/b."""
        # The integer part of log2(2^p / 3^n) is p-F[n]-1
        # except n=0. Use bit length to bracket all needed shifts.
        top=a.bit_length()-b.bit_length()
        bottom=(a*(C-B)).bit_length()-(b*C).bit_length()
        for shift in range(bottom-1,top+2):
            num=a<<max(-shift,0)
            den=b<<max(shift,0)
            lo=(num*(C-B))//den
            hi=(num*C)//den
            for k in range(bisect_left(keys,lo),bisect_right(keys,hi)):
                n=data[k][1]
                yield F[n]+shift,n

    # -++ : 1/3 < 2^h/3^v < 1/i
    for v in range(1,R):
        for h in (F[v]-1,F[v]):
            if h<v or (3<<h)<=P[v]:
                continue
            for i in (1,2):
                a=P[v]-(i<<h)
                if a<=0:
                    continue
                for p,w in below(a,P[v]):
                    for j in (1,2):
                        t=p-(j-1)
                        if admissible(S,R,h,v,t,w,i,j,D,P):
                            yield (i,j,h,v,t,w)

    # --+ : 1 < j*2^(t-h)/3^(w-v) < 2.
    for d in range(1,R+1):
        p=F[d]+1
        a=(1<<p)-P[d]
        for h,v in below(P[d],a):
            w=v+d
            for j in (1,2):
                t=h+p-(j-1)
                if admissible(S,R,h,v,t,w,-1,j,D,P):
                    yield (-1,j,h,v,t,w)


def check(limit):
    actual=Counter()
    for S in range(2,limit+1):
        for R in range(1,S):
            if not 0<(1<<S)-3**R<3**R:
                continue
            arr=list(patterns(S,R))
            lookup=set(arr)
            assert len(arr)==len(lookup)
            # Compare with the full list of all gap/count combinations.
            exhaustive=set()
            P=[3**i for i in range(R+1)]
            for i,j,h,v,t,w in product((-1,1,2),(1,2),range(S),range(R+1),range(S),range(R+1)):
                if admissible(S,R,h,v,t,w,i,j,(1<<S)-P[R],P):
                    exhaustive.add((i,j,h,v,t,w))
            assert lookup==exhaustive,(S,R,exhaustive-lookup,lookup-exhaustive)
            for bits in product((0,1),repeat=S):
                if sum(bits)!=R:
                    continue
                rem,pos=orbit(bits)
                if len(pos)!=3 or pos[0]!=(0,-1) or pos[-1][1]<=0:
                    continue
                (_, _),(h,i),(t,j)=pos
                v,w=sum(bits[1:h+1]),sum(bits[1:t+1])
                assert (i,j,h,v,t,w) in lookup
                actual[S,R,i,j]+=1
                if actual[S,R,i,j]==1:
                    print("example",S,R,''.join(map(str,bits)),pos)
    print("small checks through S =",limit,"actual per type",sorted(actual.items()))


if __name__=='__main__':
    import sys
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(16)
    cases=[(5,3),(8,5),(13,8),(27,17),(46,29),(65,41),(149,94),(485,306),(1539,971)]
    if '--large' in sys.argv:
        cases.append((75235,47468))
    for S,R in cases:
        signs=Counter()
        clustered=0
        for i,j,h,v,t,w in patterns(S,R):
            signs[i,j]+=1
            gaps=(h,t-h,S-t)
            if any(gaps[a]<=383 and gaps[(a+1)%3]<=433
                   for a in range(3)):
                clustered+=1
        print(S,R,"total",sum(signs.values()),"types",sorted(signs.items()),
              "consecutive gaps <=383,433",clustered,flush=True)
