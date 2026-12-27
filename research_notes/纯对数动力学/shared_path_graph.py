"""Exact shared DAG screen for anchored Collatz words. Standard library only.

Run python -B shared_path_graph.py --limit 512
and python -B verify_shared_path.py for independent short checks.
A survivor of a compressed graph is only a candidate.
"""
from bisect import bisect_left
from collections import Counter
from time import perf_counter
from argparse import ArgumentParser


def ceildiv(a,b):
    return -(-a//b)


def units(lo,hi):
    """Positive integers not divisible by three, trimmed at both ends."""
    lo=max(lo,1)
    return lo+(lo%3==0),hi-(hi%3==0)


def floor_sum(n,m,a,b):
    """Sum floor((a*i+b)/m), 0<=i<n. Includes negative offsets."""
    total=0
    while True:
        q,a=divmod(a,m)
        total+=q*(n*(n-1)//2)
        q,b=divmod(b,m)
        total+=q*n
        if a*n+b<m:
            return total
        n,b=divmod(a*n+b,m)
        a,m=m,a


def below(x0,x1,y0,y1,P,Q,c):
    """Number of lattice points in a rectangle with Q*y-P*x <= c."""
    if x0>x1 or y0>y1:
        return 0
    first=min(x1+1,max(x0,ceildiv(Q*y0-c,P)))
    full=min(x1+1,max(x0,ceildiv(Q*y1-c,P)))
    return ((x1+1-full)*(y1-y0+1)
            +floor_sum(full-first,Q,P,P*first+c)+(1-y0)*(full-first))


def bridge_hit(x0,x1,y0,y1,P,Q,l,u):
    """Common endpoint test on the full integer interval [l,u] of constants."""
    if x0>x1 or y0>y1:
        return False
    # Cheap tests, including the common case of a singleton endpoint.
    for x in (x0,x1):
        a,b=units(max(y0,ceildiv(P*x+l,Q)),min(y1,(P*x+u)//Q))
        if a<=b:
            return True
    if x0==x1:
        return False
    for y in (y0,y1):
        a,b=units(max(x0,ceildiv(Q*y-u,P)),min(x1,(Q*y-l)//P))
        if a<=b:
            return True
    if y0==y1:
        return False
    for e in (1,2):
        a,b=ceildiv(x0-e,3),(x1-e)//3
        for g in (1,2):
            p,q=ceildiv(y0-g,3),(y1-g)//3
            k=P*e-Q*g
            if below(a,b,p,q,P,Q,(u+k)//3)>below(a,b,p,q,P,Q,(l-1+k)//3):
                return True
    return False


class Shape:
    """All paths sharing S,R and the fixed outer lengths/weights. Reusable across heights."""
    def __init__(self,S,R,f,a,ell,r):
        self.S,self.R,self.f,self.a,self.ell,self.r=S,R,f,a,ell,r
        assert 0<=r<=ell and a*S>=f*R and (a+r)*S>=(f+ell)*R
        self.powers=powers=[1]
        self.latest=M=[0]
        self.gaps=gaps=[]
        for j in range(r):
            t=(a+j)*S//R-f
            gaps.append(t-j)
            M.append(3*M[-1]+(1<<t))
            powers.append(3*powers[-1])

    def row(self,i):
        low=max(0,self.r+i-self.ell,ceildiv((self.f+i)*self.R,self.S)-self.a)
        return range(low,min(i,self.r)+1)

    def extrema(self,i,j,k,h,split=None):
        """Bridge from cut (i,j) to (k,h) with 0<=h-j<=k-i."""
        p=self.powers
        t=h-j
        if t==0:
            return 0,0
        if split is None:
            split=bisect_left(self.gaps,k-h)
        g=max(j,min(h,split))
        early=(self.latest[g]-p[g-j]*self.latest[j])>>i
        tail=h-g
        return p[t]-(1<<t),early*p[tail]+((p[tail]-(1<<tail))<<(k-i-tail))

    def force(self,y,z,width):
        """Return the only possible left path in a nonempty fixed point.
        Also test the full remaining interval at its last vertex.
        """
        i=j=0
        x=y
        for i in range(1,min(width,self.ell)+1):
            b=x&1
            j+=b
            if j not in self.row(i):
                return None
            x=(3*x+1)//2 if b else x//2
        l,u=self.extrema(i,j,self.ell,self.r)
        target=(z<<(self.ell-i))-self.powers[self.r-j]*x
        if not l<=target<=u:
            return None
        return i,j,x

    def tail(self,i,j,width):
        """Rebase at the forced vertex. There is one bridge, then unit edges."""
        suffix=min(width,self.ell-i)
        sub=Shape(self.S,self.R,self.f+i,self.a+j,self.ell-i,self.r-j)
        cuts=[0]+list(range(max(1,sub.ell-suffix),sub.ell+1))
        return sub,*sub.build(cuts)

    def graph(self,width):
        """Use all cuts at both ends up to width, leave at most one long gap."""
        m=self.ell
        if 2*width>=m-1:
            cuts=list(range(m+1))
        else:
            cuts=list(range(width+1))+list(range(m-width,m+1))
        return self.build(cuts)

    def build(self,cuts):
        graph=[]
        for i,k in zip(cuts,cuts[1:]):
            left=self.row(i)
            edges=[]
            for h in self.row(k):
                if k==i+1:
                    if h in left:
                        edges.append((h,h,1,0,0))
                    if h-1 in left:
                        edges.append((h-1,h,3,1,1))
                else:
                    split=bisect_left(self.gaps,k-h)
                    for j in range(max(left.start,h-k+i),min(left.stop,h+1)):
                        l,u=self.extrema(i,j,k,h,split)
                        edges.append((j,h,self.powers[h-j],l,u))
            graph.append(edges)
        return cuts,graph


def solve(shape,cuts,graph,y,z,*,rule='edge',trace=None,stats=None,bridge_filter=None):
    """Two sweeps per round. Old graph is never mutated; graph may be reused.
    Returns (survived, rounds). For full cuts, survival is equivalent to closure.
    """
    assert y>0 and y%3 and z>0 and rule in ('vertex','edge','lattice')
    if z%3==0:
        return False,0
    r,p=shape.r,shape.powers
    if not graph:
        return y==z,0
    for rnd in range(1,sum(map(len,graph))+2):
        front=[{0:(y,y)}]
        for i,edges in zip(cuts,graph):
            old=front[-1]
            row={}
            for j,h,P,l,u in edges:
                if j not in old:
                    continue
                a,b=old[j]
                c,d=P*a+(l<<i),P*b+(u<<i)
                if h in row:
                    x,w=row[h]
                    c,d=min(x,c),max(w,d)
                row[h]=c,d
            front.append(row)
        if stats is not None:
            stats['vertices']+=sum(map(len,front))
            stats['edges']+=sum(map(len,graph))
            stats['max_bits']=max(stats['max_bits'],front[-1].get(r,(0,0))[1].bit_length())
        if r not in front[-1] or not (front[-1][r][0] <= z<<cuts[-1] <= front[-1][r][1]):
            return False,rnd
        if trace is not None:
            trace.append((rnd,sum(map(len,front)),sum(map(len,graph)),
                          max(len(row) for row in front),next((i for i,row in zip(cuts,front) if len(row)>1),None)))
        # back[j] stores extrema of 2^(ell-i)*z-C(suffix).
        back={r:(z,z)}
        viable={r}
        changed=False
        new=[None]*len(graph)
        for idx in range(len(graph)-1,-1,-1):
            i,k=cuts[idx],cuts[idx+1]
            old=front[idx]
            row={}
            pending=[]
            for edge in graph[idx]:
                j,h,P,l,u=edge
                if h not in back or j not in old:
                    continue
                scale=p[r-h]
                a,b=back[h]
                c,d=(a<<(k-i))-scale*u,(b<<(k-i))-scale*l
                if h in viable:
                    pending.append((edge,c,d))
                if j in row:
                    x,w=row[j]
                    c,d=min(x,c),max(w,d)
                row[j]=c,d
            keep=[]
            good=set()
            for edge,c,d in pending:
                j,h,P,l,u=edge
                if rule=='vertex':
                    c,d=row[j]
                a,b=old[j]
                den=p[r-j]
                lo=max(1,ceildiv(a,1<<i),ceildiv(c,den))
                hi=min(b>>i,d//den)
                if lo>hi:
                    continue
                if rule!='vertex' and k==i+1:
                    x=lo+((h-j-lo)&1)
                    if x%3==0:
                        x+=2
                    if x>hi:
                        continue
                else:
                    lo,hi=units(lo,hi)
                    if lo>hi:
                        continue
                    if rule!='vertex':
                        a2,b2=back[h]
                        q=p[r-h]
                        Q=1<<(k-i)
                        yl,yh=units(max(ceildiv(a2,q),ceildiv(P*lo+l,Q)),
                                    min(b2//q,(P*hi+u)//Q))
                        if yl>yh:
                            continue
                        if rule=='lattice' and not bridge_hit(lo,hi,yl,yh,P,Q,l,u):
                            continue
                        # Optional necessary condition for a non-unit edge.
                        if bridge_filter is not None and not bridge_filter(
                                i,j,k,h,lo,hi,yl,yh,l,u):
                            continue
                keep.append(edge)
                good.add(j)
            if not good:
                if stats is not None:
                    stats['cut']+=i
                return False,rnd
            changed |= len(keep)!=len(graph[idx])
            back,viable=row,good
            new[idx]=keep
        if not changed:
            return True,rnd
        # Remove edges without a path from the source before the next sweep.
        reachable={0}
        for idx,edges in enumerate(new):
            new[idx]=[e for e in edges if e[0] in reachable]
            reachable={e[1] for e in new[idx]}
        graph=new
    raise AssertionError("round bound exceeded")


def parameters(limit):
    # Exact: 2^(SR) >= 8*3^(R^2) iff SR >= bit_length(8*3^(R^2)).
    for R in range(2,2*limit//3+1):
        P=3**R
        if P >= 1<<limit:
            break
        s0=((8*P**R).bit_length()+R-1)//R
        for S in range(s0,min(limit+1,2*R)):
            yield S,R,P


def starts(S,R,P,stats):
    f=(R*R-1).bit_length()
    D=(1<<S)-P
    lim=min((R*R-1)//2,(R<<S)//(3*D))
    ell=S-f
    cache={}
    for n in range(1,lim+1,2):
        if n%3==0:
            continue
        a,y=0,n
        for i in range(1,f+1):
            bit=y&1
            a+=bit
            if S*a<R*i:
                break
            y=(3*y+1)//2 if bit else y//2
        else:
            r=R-a
            if not 0<=r<=ell:
                continue
            stats[0]+=1
            if r not in cache:
                M=0
                for j in range(a,R):
                    M=3*M+(1<<(j*S//R-f))
                cache[r]=(3**r,M)
            p,M=cache[r]
            T=(n<<ell)-p*y
            if p-(1<<r)<=T<=M:
                stats[1]+=1
                yield n,y,ell,r


def scan(limit,rule='edge',widths=(8,16,32,64),faster=False):
    assert widths and min(widths)>=1
    stats=Counter()
    candidates=[0,0]
    histogram=Counter()
    rounds=Counter()
    worst=None
    start=perf_counter()
    for S,R,P in parameters(limit):
        stats['pairs']+=1
        shapes={}
        for n,y,ell,r in starts(S,R,P,candidates):
            key=(ell,r)
            if key not in shapes:
                shapes[key]=Shape(S,R,S-ell,R-r,ell,r),{}
            shape,cache=shapes[key]
            for width in (*widths,ell):
                full=2*width>=ell-1
                k=ell if full else width
                if faster:
                    forced=shape.force(y,n,width)
                    if forced is None:
                        survived,steps=False,0
                        stats['prefix_exclusions']+=1
                    else:
                        i,j,x=forced
                        key2=(width,j)
                        if key2 not in cache:
                            cache[key2]=shape.tail(i,j,width)
                            stats['graphs']+=1
                        sub,cuts,g=cache[key2]
                        survived,steps=solve(sub,cuts,g,x,n,rule=rule,stats=stats)
                        if not survived:
                            stats['tail_exclusions']+=1
                else:
                    if k not in cache:
                        cache[k]=shape.graph(k)
                        stats['graphs']+=1
                    cuts,g=cache[k]
                    survived,steps=solve(shape,cuts,g,y,n,rule=rule,stats=stats)
                rounds[(width,steps)]+=1
                if not survived:
                    histogram[width]+=1
                    score=(min(width,ell),steps,S,R,n)
                    worst=max(score,worst) if worst else score
                    break
                if full:
                    raise AssertionError(("closed candidate",S,R,n))
    print('S <=',limit,'rule',rule,'forced',faster,'anchored starts, after extremum',candidates)
    print('exclusions by first width',sorted(histogram.items()),'max (width,rounds,S,R,n)',worst)
    print('rounds (width, maximum, total)',[(w,max(t for v,t in rounds if v==w),
        sum(t*n for (v,t),n in rounds.items() if v==w)) for w in sorted(set(v for v,t in rounds))])
    stats.pop('cut',None)
    print(dict(stats),'seconds',round(perf_counter()-start,3))
    return candidates,histogram,stats


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    parser=ArgumentParser()
    parser.add_argument('--limit',type=int,default=512)
    parser.add_argument('--rule',choices=['vertex','edge','lattice'],default='edge')
    parser.add_argument('--widths',type=int,nargs='+',default=[8,16,32,64])
    parser.add_argument('--force-prefix',action='store_true')
    args=parser.parse_args()
    scan(args.limit,args.rule,tuple(args.widths),args.force_prefix)
