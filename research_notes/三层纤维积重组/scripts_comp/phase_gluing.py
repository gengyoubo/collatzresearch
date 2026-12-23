"""Three-layer phase test. Run with python -I -B scripts_comp/phase_gluing.py."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import product
from math import gcd
from collections import Counter

getcontext().prec = 70


def log_bounds(n):
    z = F(n-1,n+1)
    terms = 64
    lo = sum(2*z**(2*i+1)/(2*i+1) for i in range(terms))
    return lo,lo+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def certified_constants():
    a,b = 114208327604,72057431991
    S = 3*a
    assert gcd(a,b)==1
    l2,u2 = log_bounds(2)
    l3,u3 = log_bounds(3)
    L = F(16533,10**15)
    assert F(16532,10**15) < S*l2-3*b*u3 < S*u2-3*b*l3 < L
    # 3^beta=2 exp(-Lambda/S); the first R fractional ranks
    # give a geometric sum bounded using 1/(1-exp(-x)) <= 1+1/x.
    A = 27*(1+a/l3)/2
    z = L/2
    E0 = A/(6*(1-z))
    E1 = A*L/48*(1+L/(3*(1-z)))
    assert E0 < 234000000000 and E1 < F(484,1000)
    assert 2*L*9*F(3484,6000) < F(18,10**11)
    print('certified E0,E1 upper bounds (display rounded)',float(E0),float(E1))


def test(w,c):
    s,k = len(w),sum(w)
    den = 2**s-3**k
    B = 0
    for j,v in enumerate(w):
        B = (3*B+(1 << j)) if v else B
    exact = c*B % den == 0
    L = s*D(2).ln()-k*D(3).ln()
    h = [s*sum(w[:i])-k*i for i in range(s)]
    height = [(D(u)*D(3).ln()/s).exp() for u in h]
    mass = [D(v)/a for v,a in zip(w,height)]
    A = sum(mass)
    M = sum(i*m for i,m in enumerate(mass))
    z = L/2
    scale = D(c)/(3*(z.exp()-(-z).exp()))
    err = scale*max(height)*A*(z*z/4+z.exp()*z**3/6)
    if err >= D('0.6'):
        return None
    phases = []
    lift = []
    x = D(c*B)/den
    j = next(i for i in range(1,s+1) if w[-i])
    for t,v in enumerate(w):
        r = next(r for r in range(6) if r%2==v and (r*2**j-c)%3==0)
        pred = scale*height[t]*((1+z*z/4)*A+L*(M/s-A/2))
        assert abs(pred-x) <= err+D('1e-50')
        y = r+6*int(((pred-r)/6-D("0.5")).to_integral_value(rounding="ROUND_CEILING"))
        phases.append(abs(y-pred))
        lift.append(y)
        M += s*mass[t]-A
        x = ((3*x+c) if v else x)/2
        j = 1 if v else j+1
    gap = max(phases)
    residual = [3**v*lift[t]+c*v-2*lift[(t+1)%s] for t,v in enumerate(w)]
    assert all(a%6==0 for a in residual)
    defect = sum((a//6)**2 for a in residual)
    rho = (-L/s).exp()
    left = sum(D(a)/height[(t+1)%s] for t,a in enumerate(residual))
    right = 2*(rho-1)*(sum(D(v)/H for v,H in zip(lift,height))-rho*c*A/(3*(1-rho)))
    assert abs(left-right) < D('1e-50')
    assert (defect==0)==exact==(gap<=err)
    if not exact:
        assert gap+err >= D('1.2')-D('1e-50')
    return exact, gap, defect, err


if __name__ == '__main__':
    certified_constants()
    for c in (1,5):
        counts = Counter()
        for s in range(2,13):
            for w in product((0,1),repeat=s):
                if not any(w) or 2**s <= 3**sum(w):
                    continue
                if any(w[i:]+w[:i] <= w for i in range(1,s)):
                    continue
                out = test(w,c)
                counts['outside' if out is None else 'pass' if out[0] else 'fail'] += 1
        print(c,counts)
        for w in [(1,0),(1,0,0),(1,0,1,0,0)]:
            out = test(w,c)
            print(c,w, None if out is None else tuple(round(float(a),6) for a in out))


