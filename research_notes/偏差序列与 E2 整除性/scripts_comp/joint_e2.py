from fractions import Fraction as F
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
from hlib import BC,word_consts

def pin(w,p,r):
    b,c=BC(w,p,r)
    return -c/b

def ok(x):
    d=x.denominator
    while d%3==0: d//=3
    return d==1

def step(x):
    return (3*x+1)/2 if x.numerator%2 else x/2

def path(x,n):
    out=[F(x)]
    for _ in range(n): out.append(step(out[-1]))
    return out

def bits(xs): return tuple(x.numerator%2 for x in xs)

def delta(w,p,r,d):
    total=0
    for i,k in enumerate((1,-2,1)):
        c,n=word_consts(w[i*p:i*p+d])
        total+=k*c*F(3)**(i*r-sum(w[:i*p])-n)
    return total

def pairs():
    for p,r,d in [(3,1,2),(5,3,1),(5,3,2),(5,3,5),(6,4,3),(8,5,3)]:
        M=(2**p-3**r)**2
        E={w:pin(w,p,r) for w in product((0,1),repeat=2*p) if ok(pin(w,p,r))}
        counts=Counter()
        for u,x in E.items():
            xs=path(x,d)
            for tail in product((0,1),repeat=d):
                w=u+tail
                L=delta(w,p,r,d)
                assert (w[d:] in E)==(L.numerator%M==0)
                if w[d:] not in E: continue
                y=E[w[d:]]
                assert xs[-1]-y==F(2**(2*p)*3**sum(w[:d]),2**d*M)*L
                counts['pairs']+=1
                if not L: counts['match']+=1
                if x>0 and y>0:
                    counts['positive']+=1
                    if not L: counts['pmatch']+=1
                    elif counts['positive']-counts['pmatch']==1:print('mismatch',''.join(map(str,w)),x,y,xs[-1],L)
        print((p,r,d),len(E),dict(counts))

def real():
    data=defaultdict(set)
    for line in Path(__file__).with_name('traj1e8_all.txt').read_text().splitlines():
        if line.startswith('SZ '):
            n,p,r=map(int,line.split()[1:])
            if abs(2**p-3**r)>1: data[n].add((p,r))
    stats=Counter()
    examples={}
    for n,scales in data.items():
        xs=path(n,336)
        w=bits(xs)
        for p,r in sorted(scales):
            assert pin(w,p,r)==n
            stats['records']+=1
            for d in range(1,2*p+1):
                for q,s in sorted(data.get(xs[d],())):
                    c,k=word_consts(w[:d])
                    y=pin(w[d:],q,s)
                    assert 2**d*y-3**k*n-c==0
                    key='same' if (p,r)==(q,s) else 'mixed'
                    if key=='same':
                        assert delta(w,p,r,d)==0
                        if all(delta(w,p,r,j)==0 for j in range(1,d)): key='plateau'
                    stats[key]+=1
                    examples.setdefault(key,(n,p,r,d,int(xs[d]),q,s))
    print('file',stats,examples)

def shifted():
    p,r,q,s=5,3,8,5
    left=[(u,x) for u in product((0,1),repeat=10) if (x:=pin(u,p,r))>0 and x.denominator==1]
    right=[(u,y) for u in product((0,1),repeat=16) if (y:=pin(u,q,s))>0 and y.denominator==1]
    print('positive integer windows',len(left),len(right))
    for d in (0,1,2,3,4,5,6,7,8,9,10):
        rows=[]
        for u,x in left:
            c,k=word_consts(u[:d])
            for v,y in right:
                if u[d:]!=v[:10-d]:continue
                K=int(2**d*y-3**k*x-c)
                assert K%1024==0
                rows.append((x,y,K))
        print('offset',d,len(rows),*[sum(z%m==0 for _,_,z in rows) for m in (5,25,25*169)],sum(z==0 for _,_,z in rows),rows[:1])

def theta_check():
    for p,r,q,s in [(3,2,5,3),(5,3,8,5),(8,5,19,12),(19,12,65,41),(65,41,84,53),(7,5,4,3)]:
        D=r*q-p*s
        assert abs(D)==1
        P=2**p-3**r
        for h in [2,3,4]:
            M=P**h
            if abs(M)==1: continue
            M=abs(M)
            v=pow(2,q,M)*pow(3,-s,M)%M
            eps=P*pow(3,-r,M)%M
            for i in range(2*p):
                for j in range(i+1):
                    b=D*(q*j-s*i)
                    coeff=1
                    val=0
                    for l in range(h):
                        val+=coeff*pow(eps,l,M)
                        coeff=coeff*(b-l)//(l+1)
                    assert (pow(v,D*(r*i-p*j),M)*val-pow(2,i,M)*pow(3,-j,M))%M==0
    print('theta checks passed')

def large():
    a,b,p,r=114208327604,72057431991,10439860591,6586818670
    def logs(x):
        z=F(x-1,x+1)
        n=60
        low=2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
        return low,low+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    l,u=logs(2)
    v,w=logs(3)
    assert a*l>b*w and a*r-b*p==-1
    eps=p*l-r*w
    assert eps>0 and eps/(1+eps)>F(1,10**11)
    assert 12*2*p*10**22<2**111
    Q,R=103768467013,65470613321
    assert abs(r*Q-p*R)==1 and abs(a*R-b*Q)==1
    assert 0<3*(a*u-b*v)<F(1,10**10)
    for i,j in ((p,r),(Q,R)):
        low,high=i*l-j*w,i*u-j*v
        assert -F(1,10**10)<low<high<F(1,10**10)
        assert low>F(2,10**12) or high<-F(2,10**12)
        assert i<=104000000000 and 2*i<3*a
    assert 36*104000000000*10**24 < 4*10**36
    assert 3*(10*4*10**36+9*3*a)<2**127
    print('overlap 111 and mixed overlap 127 certified')

if __name__=='__main__':
    pairs()
    real()
    shifted()
    theta_check()
    large()
