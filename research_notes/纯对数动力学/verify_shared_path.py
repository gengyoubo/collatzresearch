"""Independent, deterministic short checks for shared_path_graph.py."""
from itertools import product
from random import Random
from shared_path_graph import (Shape, parameters, starts, floor_sum, below, bridge_hit,
                               solve, units)
from verify_phase_bands import affine, bits
from verify_restricted_layer import Layer


def rectangles():
    rand=Random(137)
    cases=0
    for _ in range(10000):
        P,Q=3**rand.randrange(10),2**rand.randrange(14)
        x,y=rand.randrange(1,12),rand.randrange(1,12)
        x0,x1=units(x,x+rand.randrange(16))
        y0,y1=units(y,y+rand.randrange(16))
        l=rand.randrange(-P*16,Q*20)
        u=l+rand.randrange(1,2*max(P,Q)+1)
        pts=[(a,b,Q*b-P*a) for a in range(x0,x1+1) for b in range(y0,y1+1)]
        assert below(x0,x1,y0,y1,P,Q,u)==sum(c<=u for a,b,c in pts)
        good=any(a%3 and b%3 and l<=c<=u for a,b,c in pts)
        assert bridge_hit(x0,x1,y0,y1,P,Q,l,u)==good
        n,m,a,b=rand.randrange(20),rand.randrange(1,40),rand.randrange(100),rand.randrange(-200,200)
        assert floor_sum(n,m,a,b)==sum((a*i+b)//m for i in range(n))
        cases+=1
    print("floor sums and rectangles",cases)


def words():
    samples=positive=negative=edges=0
    for S in range(2,11):
        for R in range(1,S):
            groups={}
            for v in product('01',repeat=S):
                if v.count('1')!=R or any(v[:i].count('1')*S<i*R for i in range(S+1)):
                    continue
                w=''.join(v)
                for f in (0,1,S//2):
                    h=(S-f)//3 if f else 0
                    mid=w[f:S-h]
                    groups.setdefault((f,w[:f].count('1'),len(mid),mid.count('1')),set()).add(mid)
            for (f,a,ell,r),mids in groups.items():
                shape=Shape(S,R,f,a,ell,r)
                for width in (0,1,ell):
                    cuts,G=shape.graph(width)
                    for i,k,es in zip(cuts,cuts[1:],G):
                        actual={}
                        for w in mids:
                            key=(w[:i].count('1'),w[:k].count('1'))
                            actual.setdefault(key,[]).append(affine(w[i:k])[1])
                        assert len(es)==len(actual)
                        for j,h,P,l,u in es:
                            values=actual[j,h]
                            assert (P,l,u)==(3**(h-j),min(values),max(values))
                            edges+=1
                    for w in mids:
                        P,C=affine(w)
                        Q=1<<ell
                        y=(-C*pow(P,-1,Q))%Q
                        if not y%3:
                            y+=Q
                        z=(P*y+C)//Q
                        assert y%3 and z%3 and bits(y,ell)==w
                        for rule in ('vertex','edge','lattice'):
                            ok,_=solve(shape,cuts,G,y,z,rule=rule)
                            assert ok,(S,R,w,width,y,z,rule)
                            positive+=1
                            if width==ell:
                                assert not solve(shape,cuts,G,y,z+3,rule=rule)[0]
                                negative+=1
                        samples+=1
    print("shape samples, exact extrema, retained true paths, rejected wrong targets",
          samples,edges,positive,negative)


def crosscheck():
    tested=0
    pairs=list(parameters(128))
    assert [(S,R) for S,R,_ in pairs]==[(S,R) for R in range(2,129) for S in range(1,min(129,2*R))
                                         if 2**(S*R)>8*3**(R*R)]
    for S,R,P in [*pairs,(319,201,3**201)]:
        f=(R*R-1).bit_length()
        for n,y,ell,r in starts(S,R,P,[0,0]):
            o=Layer(S,R,n,bits(n,f),'')
            A=o.anchor()
            assert o.y==y and o.ell==ell and o.r==r
            old,steps,_=o.iterate(A,'unit')
            shape=Shape(S,R,f,R-r,ell,r)
            cuts,G=shape.graph(ell)
            ok,j=solve(shape,cuts,G,y,n,rule='vertex')
            assert bool(old)==ok
            assert steps==j,(S,R,n,steps,j)
            assert solve(shape,cuts,G,y,n,rule='lattice')[0]==ok
            tested+=1
    print("whole graph vs part XIII, same vertex result and rounds",tested)


def forced_checks():
    tests=0
    for S,R,P in [*parameters(128),(319,201,3**201)]:
        for n,y,ell,r in starts(S,R,P,[0,0]):
            obj=Shape(S,R,S-ell,R-r,ell,r)
            for width in (1,4,8,16):
                c,g=obj.graph(width)
                forced=obj.force(y,n,width)
                if forced:
                    i,j,x=forced
                    sub,cc,gg=obj.tail(i,j,width)
                for rule in ('vertex','edge','lattice'):
                    fast=bool(forced) and solve(sub,cc,gg,x,n,rule=rule)[0]
                    assert fast==solve(obj,c,g,y,n,rule=rule)[0],(S,R,n,width,rule)
                    tests+=1
    print("forced vs simultaneous",tests)


def last_six():
    for S,R in ((214,135),(279,176),(298,188),(344,217),(363,229),(382,241)):
        n=703
        f=(R*R-1).bit_length()
        u=bits(n,f)
        a=u.count('1')
        y=(3**a*n+affine(u)[1])>>f
        obj=Shape(S,R,f,a,S-f,R-a)
        k=66 if S in (214,279) else 65
        i,j,x=obj.force(y,n,k-1)
        sub,c,g=obj.tail(i,j,k-1)
        assert solve(sub,c,g,x,n,rule='lattice')[0]
        assert obj.force(y,n,k) is None and (f+k)*R>bits(n,f+k).count('1')*S
        print("703, S,R and first extra anchor failure",S,R,k)


def surviving_bridge():
    S,R,n=2826,1783,8191
    assert 8*3**(R*R)<1<<(S*R)
    f=(R*R-1).bit_length()
    w=bits(n,54)
    assert f==22 and next(i for i in range(1,55) if S*w[:i].count('1')<R*i)==43
    a=w[:f].count('1')
    y=(3**a*n+affine(w[:f])[1])>>f
    obj=Shape(S,R,f,a,S-f,R-a)
    for width in (8,16,32):
        ok,steps=solve(obj,*obj.graph(width),y,n,rule='lattice')
        assert ok==(width<32)
        if ok:
            j=w[:f+width].count('1')-a
            x=(3**(a+j)*n+affine(w[:f+width])[1])>>(f+width)
            l,h=obj.extrema(width,j,S-f-width,R-a)
            target=(n<<(S-f-width))-3**(R-a-j)*x
            assert l<target<h and x%3 and n%3
        print("2826 bridge width, survives, rounds",width,ok,steps)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    rectangles()
    words()
    crosscheck()
    forced_checks()
    last_six()
    surviving_bridge()
