from itertools import combinations
from math import gcd
from g2_triple_dot import rem
def stats(w):
    S,R=len(w),w.count('1')
    D=2**S-3**R
    B=(3*rem(w)-D)//8
    v=abs(B)//gcd(B,D)
    odd=v//(v&-v)
    p1=all(gcd(odd,c//gcd(c,D))==1 for i in range(3,S) if w[i]=='1' for c in (rem(w[i:]),))
    k1=p1 and (v%2==1 or w.rindex('1')<=3)
    return p1,k1,B,D

def height(w):
    p=w.index('01')+1 if '01' in w else 0
    w=w[p:]+w[:p]
    i=0
    lo=hi=1
    while i<len(w):
        j=w.index('0',i)
        k=w.find('1',j)
        if k<0:k=len(w)
        l,z=j-i,k-j
        r=(1+2**z)*pow(3,-l,2**(z+1))%2**(z+1)
        if (2**l*r-1)%3==0:r+=2**(z+1)
        lo*=2**z*(2**l*r-1)
        hi*=3**l*r-1
        i=k
    return lo>hi

def run():
    count=[0]*13
    best=None
    for S in range(5,23):
        for R in range(3,S):
            if S>=2*R or 2**(R*S)<8*3**(R*R):continue
            for pos in combinations(range(3,S),R-2):
                w='110'+''.join('1' if i in pos else '0' for i in range(3,S))
                if w in (w+w)[1:-1]:continue
                p,k,B,D=stats(w)
                count[0]+=1;count[1]+=p;count[2]+=k
                cuts=[w[i:]+w[:i] for i in range(S) if (w+w)[i:i+3]=='110']
                if w!=min(cuts):continue
                a=[stats(x) for x in cuts]
                ap=all(t[0] for t in a)
                ak=all(t[1] for t in a)
                big=min(t[2] for t in a)>=D
                count[3]+=1;count[4]+=ap;count[5]+=ak;count[6]+=big;count[7]+=big and ap;count[8]+=big and ak
                if R>=4:
                    for x,t in zip(cuts,a):assert t[1]==(t[0] and x[3]=='0')
                if ap:
                    blocked=height(w)
                    count[9]+=blocked
                    count[10]+=blocked and big
                    count[11]+=blocked and ak and big
                    count[12]+=not blocked and ak
                if ak and big and len(a)>1:
                    best=max(best or (0,''),(min(t[2] for t in a)/D,w))
    print(count,best)
if __name__=='__main__':run()
