"""Young's inequality for G9.3. Exact integer checks including noncoprime words."""
from itertools import combinations
from math import gcd
from g9_3_band import heights, fewest_outside
from g9_3_visits import mech


def verify(H, r):
    s = len(H)
    g = gcd(s, r)
    e = fewest_outside(H)
    # 2 * mean and 12 * variance excess.
    m2, rem = divmod(2*sum(H), s)
    assert rem == 0
    v12, rem = divmod(3*sum((2*x-m2)**2 for x in H), s)
    assert rem == 0
    v12 -= s*s-g*g
    # Each jittered interval is split into 2g half-unit cells. The linear
    # energy difference is integrated exactly at their midpoints.
    scale = 2*g
    p = n = tall = gap4 = 0
    linear4 = [0, 0]
    extra = [0, 0]
    tau = [0, 0]
    hist = [0]*(2*s)
    for value in H:
        for j in range(scale):
            x4 = 4*value-2*m2-2*g+2*j+1
            k, z4 = divmod(x4+2*s, 4*s)
            hist[z4//2] += 1
            if k == 0:
                continue
            p += k > 0
            n += k < 0
            tall += (abs(k)-1)**2
            side = int(k < 0)
            linear4[side] += 2*(z4 if k > 0 else 4*s-z4)
            extra[side] += abs(k)-1
            tau[side] += abs(k) >= 2
            gap4 += 2*abs(k)*(z4 if k > 0 else 4*s-z4)+4*s*abs(k)*(abs(k)-1)
    assert min(hist) == max(hist) == g
    assert 3*gap4 == v12*scale
    assert e*scale <= p+n
    a = e*scale
    # At the two inverse-function cutoffs, verify each linear bound
    # separately, followed by the joint error estimate.
    cut = [p+max(0, a-n), n+max(0, a-p)]
    assert p+extra[0] == n+extra[1]
    for i, mass in enumerate((p, n)):
        conjugate = mass**2 + (cut[i]-mass)**2
        assert scale*linear4[i] >= 4*(conjugate-cut[i]*tau[i])
    assert sum(x*y for x, y in zip(cut, tau)) <= s*scale*sum(extra)
    bound = p*p+n*n+max(0, a-n)**2+max(0, a-p)**2
    assert v12*scale**2 >= 12*(bound+s*tall*scale)
    assert bound >= a*a
    # Cone bound for the height peak: t=(2 max H - 2 mean - 3s)_+/(2s).
    u = max(0, 2*max(H)-m2-3*s)
    assert 24*(s-r)*r*s*tall >= scale*u**3
    if g == 1:
        assert v12 >= 12*e*(e+1)
    return e, v12


def exhaustive(limit=15):
    count = noncoprime = equality = 0
    for s in range(2, limit+1):
        for r in range(1, s):
            for pos in combinations(range(s), r):
                w = [0]*s
                for i in pos:
                    w[i] = 1
                e, v12 = verify(heights(w), r)
                count += 1
                noncoprime += gcd(r, s) > 1
                equality += gcd(r, s) == 1 and e > 0 and v12 == 12*e*(e+1)
    print(f"{count} words, {noncoprime} noncoprime, {equality} nontrivial coprime equalities")


def extremal(s, r, e):
    assert gcd(s, r) == 1 and 0 < 2*e <= min(r, s-r)
    w = mech(s, r)
    original = heights(w)
    changed = set()
    for t, h in enumerate(original):
        i = min(h, s-1-h)
        if i >= e or (e-i) % 2 == 0:
            continue
        u = (t-1) % s
        assert u not in changed and t not in changed
        changed.update((u, t))
        assert (w[u], w[t]) == ((1, 0) if h == i else (0, 1))
        w[u], w[t] = w[t], w[u]
    return w


def sharp_cases():
    total = 0
    for s, r in [(8, 5), (13, 8), (84, 53), (2357, 1487)]:
        bound = min(r, s-r)//2
        cases = sorted({1, 2, 3, 4, bound-1, bound})
        for e in cases:
            if not 1 <= e <= bound:
                continue
            w = extremal(s, r, e)
            assert verify(heights(w), r) == (e, 12*e*(e+1))
            total += 1
    print(f"{total} extremal constructions passed")


if __name__ == "__main__":
    sharp_cases()
    exhaustive()
