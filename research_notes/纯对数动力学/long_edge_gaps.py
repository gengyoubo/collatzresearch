"""Long-edge gap certificates for G2.2', using arbitrary precision integers."""
from math import gcd
from shared_path_graph import Shape,solve,ceildiv
from verify_phase_bands import bits,affine


def put(row,m,lo,hi,g):
    """Store (min,max,gcd of all differences). g=0 means singleton."""
    key=lo%m
    e=row.get(key)
    if e is None:
        row[key]=(lo,hi,g)
    else:
        a,b,c=e
        row[key]=(min(a,lo),max(b,hi),gcd(c,g,lo-a))


def profile(o,d,m):
    """All bridge endpoints simultaneously; the bridge starts at the source."""
    assert m>=1 and 0<=d<=o.ell
    old={0:{0:(0,0,0)}}
    power=1
    for i in range(d):
        nxt={}
        for j in o.row(i+1):
            row={}
            if j in old:
                row.update(old[j])
            if j-1 in old:
                for a,b,g in old[j-1].values():
                    put(row,m,3*a+power,3*b+power,3*g)
            nxt[j]=row
        old=nxt
        power*=2
    return old


def hit(x,vl,vh,Q,P,row,m,with_gcd=True):
    # Each class gives an interval intersected with a 1-D lattice for v.
    for a,b,g in row.values():
        l=max(vl,ceildiv(a+P*x,Q))
        h=min(vh,(b+P*x)//Q)
        if l>h:
            continue
        if a==b:
            if l%3:
                return True
            continue
        if not with_gcd:
            g=m
        common=gcd(Q,g)
        if (a+P*x)%common:
            continue
        step=g//common
        first=l+(((a+P*x)//common*pow(Q//common,-1,step)-l)%step)
        if first%3==0:
            if step%3==0:
                continue
            first+=step
        if first<=h:
            return True
    return False


class ResidueGuard:
    def __init__(self,shape,d,m,with_gcd=True):
        self.d=d
        self.m=m
        self.gcd=with_gcd
        self.table=profile(shape,d,m)

    def __call__(self,i,j,k,h,x0,x1,vl,vh,l,u):
        assert i==j==0 and k==self.d and x0==x1
        return hit(x0,vl,vh,1<<k,3**h,self.table[h],self.m,self.gcd)


def instance(S,R,n,w):
    f=(R*R-1).bit_length()
    m=f+w
    prefix=bits(n,m)
    assert all(prefix[:i].count('1')*S>=i*R for i in range(m+1))
    a=prefix.count('1')
    x=(3**a*n+affine(prefix)[1])>>m
    assert 0<2*n<R*R and n%3 and x%3 and S-m>w+1
    o=Shape(S,R,m,a,S-m,R-a)
    sub,c,g=o.tail(0,0,w)
    return sub,c,g,x,n


def run(case,m=None,with_gcd=True):
    o,c,g,x,n=case
    guard=ResidueGuard(o,c[1],m,with_gcd) if m else None
    return solve(o,c,g,x,n,rule='lattice',bridge_filter=guard)


def tail_profile(o,d,t,H):
    """Same residue bounds and strides as profile(o,d,3**H)[t].
    Only the last min(H,t) odd positions need residue states.
    """
    assert H>=0 and 0<=d<=o.ell and t in o.row(d)
    start=max(0,t-H)
    # The earliest odd position that can be delayed at least one place.
    b=next((g for g in range(start) if o.gaps[g]>0),start)
    old={}
    for i in range(start,d+1):
        J=o.row(i)
        nxt={}
        if start in J and t-start<=d-i:
            l,u=o.extrema(0,0,i,start)
            nxt[start]={0:(l,u,0 if l==u else 1<<b)}
        # When i==start there is no other reachable state.
        for j in range(max(start+1,J.start,t-d+i),min(J.stop,t+1)):
            row=old.get(j,{}).copy()
            mod=3**(H-t+j)
            for a,c,g in old.get(j-1,{}).values():
                put(row,mod,3*a+(1<<(i-1)),3*c+(1<<(i-1)),3*g)
            if row:
                nxt[j]=row
        old=nxt
    return old[t]


class SmoothGuard:
    """Filter by 2**k * 3**H. A known x fixes the entire dyadic part."""
    def __init__(self,o,d,x,k,H):
        assert 0<=k<=d and H>=0
        self.o,self.x,self.d,self.k,self.H=o,x,d,k,H
        self.rows={}
        self.sub=None
        j=0
        v=x
        for i in range(1,k+1):
            b=v&1
            j+=b
            if j not in o.row(i):
                return
            v=(3*v+1)//2 if b else v//2
        self.sub=Shape(o.S,o.R,o.f+k,o.a+j,o.ell-k,o.r-j)
        self.u,self.j=v,j

    def __call__(self,i,j,k,h,x0,x1,vl,vh,l,u):
        assert i==j==0 and k==self.d and x0==x1==self.x
        if self.sub is None:
            return False
        D=self.d-self.k
        t=h-self.j
        if t not in self.sub.row(D):
            return False
        if t not in self.rows:
            self.rows[t]=tail_profile(self.sub,D,t,self.H)
        return hit(self.u,vl,vh,1<<D,3**t,self.rows[t],3**self.H)


def smooth(case,k,H):
    o,c,g,x,n=case
    return solve(o,c,g,x,n,rule='lattice',bridge_filter=SmoothGuard(o,c[1],x,k,H))


def bench(limit=128):
    from shared_path_graph import starts,parameters
    from collections import Counter
    for w in (8,16):
        tests=Counter()
        diff=[]
        for S,R,P in parameters(limit):
            for n,y,l,r in starts(S,R,P,[0,0]):
                if l<=2*w+1:
                    continue
                sh=Shape(S,R,S-l,R-r,l,r)
                if not sh.force(y,n,w):
                    continue
                case=instance(S,R,n,w)
                if not run(case)[0]:
                    continue
                tests["original"]+=1
                k=min(6,l-2*w)
                a,b,both=[smooth(case,K,H)[0] for K,H in ((k,0),(0,4),(k,4))]
                tests["binary eliminated"]+=not a
                tests["ternary eliminated"]+=not b
                tests["joint eliminated"]+=not both
                assert not both or a and b
                if a and not b:
                    diff.append((S,R,n))
                if a and b and not both:
                    print("joint only",w,S,R,n)
        print("width",w,dict(tests),"ternary only",diff)
