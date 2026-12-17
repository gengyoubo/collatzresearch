"""Common integer ratio and angle tests for G9.3-angle.md, standard library."""
from itertools import product
from math import gcd
from decimal import Decimal, localcontext


def data(w):
    Q, T, heights = [], [0], []
    s, r = len(w), sum(w)
    count = 0
    for i, b in enumerate(w):
        Q.append((1 << i)*3**(r-count))
        T.append(T[-1]+b*Q[-1])
        heights.append(r*i-s*count)
        count += b
    Q.append(1 << s)
    return Q, T, heights


def decode(w, t, length):
    value, p = 0, 1
    for j in range(length):
        if w[(t+j) % len(w)]:
            value = 3*value+(1 << j)
            p *= 3
    mod = 1 << length
    return -value*pow(p, -1, mod) % mod


def common_ratio(w):
    s, r = len(w), sum(w)
    Q, T, H = data(w)
    D = Q[-1]-Q[0]
    c = T[-1]//3
    assert T[-1] == 3*c and D > 0
    B = (3+((r << s)+D-1)//D)*max(Q)
    L = [((B-1)//(3*x)).bit_length() for x in Q[:-1]]
    a = [decode(w, i, length) for i, length in enumerate(L)]
    a.append(a[0])
    L.append(L[0])
    # Add T_S = 3c to every coordinate.  The common denominator becomes
    # 3^(R+1) + 3D = 3*2^S, and the scalar remains the same integer.
    Z = [3*x*y+T[-1]-t for x, y, t in zip(Q, a, T)]
    assert all(0 <= z < 3*B for z in Z[:-1])
    assert Z[0] > 0 and Z[-1] == 3*2**s*a[0]
    assert Z[-1]-Z[0] == 3*(D*a[0]-c)
    for i, b in enumerate(w):
        assert B <= 3*Q[i]*2**L[i] < 2*B and L[i+1] >= L[i]-1
        err = 2*a[i+1]-3**b*a[i]-b
        assert err % 2**L[i] == 0
        assert Z[i+1]-Z[i] == 3**(1-b)*Q[i]*err
    n = len(Z)
    sq = sum(z*z for z in Z)
    gram = n*sq-sum(Z)**2
    assert 0 < sq <= sum(Z)**2 and (gram == 0) == (c % D == 0)
    if gram:
        delta = max(abs(x-y) for x,y in zip(Z, Z[1:]))
        assert 3*delta >= B and max(Z) <= 10*delta
        assert 200*gram >= sq
    else:
        assert c//D == a[0] > 0 and all(z == 3*2**s*a[0] for z in Z)
    return H, gram == 0


def lag_excess(H, r):
    s = len(H)
    g = gcd(s, r)
    # V = (s sum H^2 - (sum H)^2)/s^2 - (s^2-g^2)/12.
    v12, rem = divmod(12*(s*sum(x*x for x in H)-sum(H)**2), s*s)
    assert not rem
    v12 -= s*s-g*g
    loss = 0
    for j in range(1, s):
        residue = j*r % s
        for t, h in enumerate(H):
            b, rem = divmod(H[(t+j) % s]-h-residue, s)
            assert not rem
            loss += b*(b+1)
    assert 6*loss == v12
    return v12


def check_angles(H, r, v12, powers):
    # Extra high-precision numerical check, distinct from the exact identities.
    s = len(H)
    def at(i):
        if i not in powers:
            powers[i] = Decimal(9)**(Decimal(i)/s)
        return powers[i]
    def sec2(values):
        return sum(at(i) for i in values)*sum(at(-i) for i in values)/(s*s)
    excess = sec2(H)-sec2([i*r % s for i in range(s)])
    assert excess + Decimal('1e-36') >= Decimal(64)*v12/(108*s*s)


def run(limit=12):
    count = exact = numeric = 0
    with localcontext() as ctx:
        ctx.prec = 55
        for s in range(2, limit+1):
            powers = {}
            for w in product((0, 1), repeat=s):
                r = sum(w)
                if r == 0 or 3**r >= 2**s:
                    continue
                H, parallel = common_ratio(w)
                v12 = lag_excess(H, r)
                count += 1
                exact += parallel
                if s <= 10:
                    check_angles(H, r, v12, powers)
                    numeric += 1
    assert 400**(400*153) < (3**3*397**397)**153*2**4000
    print(f"{count} exact vector and lag tests, {exact} parallel, {numeric} decimal angle checks")
    print("H2(3/400) < 10/153 by integer powers")


if __name__ == "__main__":
    run()
