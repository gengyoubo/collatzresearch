"""Independent enumeration, compressed graph certificates and the scan in part XV."""
from itertools import product,combinations
from math import gcd
from long_edge_gaps import (profile,tail_profile,hit,instance,run,smooth,bench,
                            SmoothGuard,Shape,solve,affine,bits)
from verify_restricted_layer import degree


def small():
    checked=paths=probes=0
    for S in range(2,11):
        for R in range(1,S):
            for f in range(0,min(S,4)):
                for a in range(min(R,f)+1):
                    if a*S<f*R or R-a>S-f:
                        continue
                    o=Shape(S,R,f,a,S-f,R-a)
                    for d in {o.ell,o.ell//2}:
                        exact={t:[] for t in o.row(d)}
                        for v in map(''.join,product('01',repeat=d)):
                            if all(v[:i].count('1') in o.row(i) for i in range(d+1)):
                                exact[v.count('1')].append(affine(v)[1])
                        for t,cs in exact.items():
                            assert len(set(c%(1<<d) for c in cs))==len(cs)
                            if len(cs)>1:
                                assert sorted(cs)[1]-min(cs)==1<<(t-1)
                            paths+=len(cs)
                        for m in (1,2,3,5,7,9,12,27,81):
                            table=profile(o,d,m)
                            for t,cs in exact.items():
                                actual={}
                                for c in cs:
                                    actual.setdefault(c%m,[]).append(c)
                                expected={j:(min(vals),max(vals),gcd(*(v-min(vals) for v in vals)))
                                          for j,vals in actual.items()}
                                assert expected==table[t]
                                if m in (1,3,9,27,81):
                                    assert expected==tail_profile(o,d,t,(1,3,9,27,81).index(m))
                                checked+=1
                        if not d:
                            continue
                        k,H=min(3,d),2
                        table=profile(o,d,(1<<k)*3**H)
                        for t,cs in exact.items():
                            Q,P=1<<d,3**t
                            x0=(-cs[0]*pow(P,-1,Q))%Q
                            if x0%3==0:
                                x0+=Q
                            v0=(cs[0]+P*x0)//Q
                            for x in (1,5,x0):
                                guard=SmoothGuard(o,d,x,k,H)
                                for lo,hi in ((1,3),(v0,v0),(v0+1,v0+4)):
                                    a=guard(0,0,d,t,x,x,lo,hi,min(cs),max(cs))
                                    b=hit(x,lo,hi,Q,P,table[t],(1<<k)*3**H)
                                    brute=any(v%3 and l<=Q*v-P*x<=u and
                                              (g==0 or (Q*v-P*x-l)%g==0)
                                              for v in range(lo,hi+1) for l,u,g in table[t].values())
                                    assert a==b==brute
                                    if x==x0 and lo==hi==v0:
                                        assert a
                                    probes+=1
    print("paths, profile rows, conditional lattice probes",paths,checked,probes)


def binary_example():
    for S,R,n,w,k in [(2826,1783,8191,8,13),(2826,1783,8191,16,5),
                       *((s,r,703,64,k) for s,r,k in ((214,135,2),(279,176,2),(298,188,1),
                                                     (344,217,1),(363,229,1),(382,241,1)))]:
        o,c,g,x,z=case=instance(S,R,n,w)
        d=c[1]
        assert run(case)[0] and not smooth(case,k,0)[0]
        for h in [k-1,k]:
            M=1<<h
            support={affine(p)[1]*pow(3,-p.count('1'),M)%M
                     for p in map(''.join,product('01',repeat=h))
                     if all(p[:i].count('1') in o.row(i) for i in range(h+1))}
            assert ((-x)%M in support)==(h<k)
            if h==k:
                degs=set()
                for t in o.row(d):
                    degs.add(max([0]+[min(min(t,i)-max(o.row(i).start,t+i-d),h+1-i)
                                      for i in range(1,min(d,h+1))]))
                print("binary",S,w,k,x,(-x)%M,len(support),degs)
                if S==2826 and w==16:
                    assert set(range(32))-support=={0,11,12,16,22,24}
                    assert degs=={3}


def examples():
    for params in ((62,39,47,8),(78,49,31,8),(86,54,31,8),(105,66,47,8),
                   (113,71,31,16),(121,76,31,16)):
        o,c,g,x,n=case=instance(*params)
        guards=[SmoothGuard(o,c[1],x,k,h) for k,h in ((6,0),(0,4))]
        old=solve(o,c,g,x,n,rule='lattice',
                  bridge_filter=lambda *a:all(guard(*a) for guard in guards))
        joint=smooth(case,6,4)
        assert old[0] and not joint[0]
        print("independent and joint",params,old,joint)
    o,c,g,x,n=instance(62,39,47,8)
    assert (x,c[1])==(445,35)
    C=(146<<35)-3**21*x
    assert C==361664626393 and C%81==46
    assert tail_profile(o,35,21,4)[46]==(10465333939,391840979320,81)
    a=SmoothGuard(o,35,x,6,4)
    assert (a.u,a.j)==(566,4)
    T=(146<<29)-3**17*a.u
    assert T==5289820894 and T%81==64
    assert tail_profile(a.sub,29,17,0)[0]==(129009091,6333158056,1)
    assert tail_profile(a.sub,29,17,4)[64]==(134194627,4492120744,81)
    # Independent maximum via the positions of the last four ones.
    choices=[]
    for p in combinations(range(13,29),4):
        if any((25+i)*39>(31+j)*62 for j,i in enumerate(p)):
            continue
        end=sum((1<<i)*3**(3-j) for j,i in enumerate(p))
        if end%81!=64:
            continue
        first=sum((1<<min((18+j)*62//39-25,p[0]-13+j))*3**(12-j) for j in range(13))
        choices.append((81*first+end,p))
    assert len(choices)==43 and max(choices)==(4492120744,(21,22,24,28))
    assert not smooth(case,6,3)[0] and not smooth(case,4,4)[0]
    L=[max(o.row(i).start,21+i-35) for i in range(36)]
    U=[min(i,21) for i in range(36)]
    assert [degree(L,U,q) for q in (0,64,81,5184)]==[9,3,9,9]
    case=instance(54,34,71,8)
    assert run(case)[0] and not run(case,5,False)[0]
    assert profile(case[0],27,5)[18][2]==(387289417,11789218792,5)
    case=instance(54,34,31,18)
    assert run(case,17,False)[0] and not run(case,17)[0]
    assert profile(case[0],7,17)[4][1]==(103,358,51)
    assert 290%17==1 and (290-103)%51
    assert sorted(affine(v)[1] for v in map(''.join,product('01',repeat=7))
                  if v.count('1')==4 and affine(v)[1]%17==1
                  and all(v[:i].count('1') in case[0].row(i) for i in range(8)))==[103,205,358]


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    small()
    binary_example()
    examples()
    bench()
