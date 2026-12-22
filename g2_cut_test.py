"""Check the all-cuts counterexample and the scalar bounds for the large case."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from g2_triple_dot import check, rem
from g3_1.certified_cycle_logs import unit_log_bounds


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    w = '1'*15+'0'*9
    assert w not in (w+w)[1:-1]
    assert 2**(24*15) > 8*3**(15*15) and 2**47 < 3**30
    assert gcd(rem(w),2**24-3**15)==1
    scores = []
    for t in range(24):
        v=w[t:]+w[:t]
        for i,j in combinations(range(1,24),2):
            _,info=check(v,i,j)
            assert info[7]==186793
            scores.append((abs(info[-2]),t,i,j,info[-2]))
    assert len(scores)==6072 and min(scores)==(294484,6,6,20,-294484)
    print('cuts, minimum (abs L,t,i,j,L):',len(scores),min(scores))

    S,R=342624982812,216172295973
    s,r=S//3,R//3
    a,b=unit_log_bounds(F(2),40)
    c,d=unit_log_bounds(F(3,2),40)
    low,high=(S-R)*a-R*d,(S-R)*b-R*c
    assert F(1,2**40)<low<high<F(1,10**10)
    assert R*low>3*b and high<a/2
    # 1/m = (exp(Lambda)-1)/(1-rho**R); exp(y) <= 1/(1-y).
    rho=F(2,3)
    assert R>=12 and rho**12<F(1,100)
    assert high/(1-high)*F(100,99)<F(1,100)
    assert s-r>=47
    assert F(2**47,2**40*48)>1
    mass=lambda a,k:rho**a*(1-rho**k)
    assert max(mass(1,1),mass(2,3),rho**3)==F(76,243)
    assert min(mass(1,2),mass(2,4))==F(260,729)
    assert F(99,100)/(3*F(101,100)**2) > F(8,25)
    assert F(8,25)-F(76,243)>F(1,1200)
    assert F(260,729)*F(100,101)-F(1,3)>F(1,1200)
    print('large case: Lambda in',float(low),float(high),'R delta ~',float(R*low/b))


if __name__=='__main__':
    main()
