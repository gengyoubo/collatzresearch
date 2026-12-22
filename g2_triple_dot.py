"""Exact checks of the three-block test for 3|S and 3|R."""
from itertools import combinations
from math import gcd
from collections import Counter


def rem(word):
    c = 0
    for i,b in enumerate(word):
        if b == '1':
            c = 3*c + (1 << i)
    return c


def check(word, i, j):
    S, R = len(word), word.count('1')
    s,r = S//3,R//3
    P,Q = 3**r,2**s
    d,H = Q-P, Q*Q+Q*P+P*P
    D = d*H
    blocks = (word[:i],word[i:j],word[j:])
    ss = [len(b) for b in blocks]
    rr = [b.count('1') for b in blocks]
    a = [0,i-s,j-2*s]
    b = [0,r-rr[0],2*r-rr[0]-rr[1]]
    A = [2**(x-min(a)) for x in a]
    B = [3**(y-min(b)) for y in b]
    u,v,w = [A[t]*B[(t+1)%3]*rem(blocks[t]) for t in range(3)]
    C = P*P*u + P*Q*v + Q*Q*w
    assert C == A[0]*B[0]*rem(word)
    M,L = u+v+w, P*(u-w)+Q*(v-w)
    E = u*u+v*v+w*w-u*v-v*w-w*u
    assert gcd(d,H)==1 and gcd(D,rem(word)) == gcd(d,M)*gcd(H,L)
    X,Y,Z = [A[t]*B[t]*rem(word[h:]+word[:h]) for t,h in enumerate((0,i,j))]
    assert D*L == H*(Z-X)
    assert D*D*E == H*(X*X+Y*Y+Z*Z-X*Y-Y*Z-Z*X)
    assert L%H or E%H==0
    return (M%d==0, L%H==0, E%H==0), (word,i,j,ss,rr,(u,v,w),d,H,M,L,E)


def main():
    counts,examples = Counter(),{}
    words=0
    for S in range(6,16,3):
        for R in range(3,S,3):
            if 3**R>=2**S: continue
            for pos in combinations(range(S),R):
                word = ''.join('1' if t in pos else '0' for t in range(S))
                if word in (word+word)[1:-1]: continue
                words+=1
                for i,j in combinations(range(1,S),2):
                    key,detail=check(word,i,j)
                    counts[key]+=1
                    if detail[6]>1 and len(set(detail[3]))>1 and len(set(detail[4]))>1:
                        examples.setdefault(key,detail)
    print(words, sum(counts.values()), counts)
    for k,v in examples.items(): print(k,v)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    main()
