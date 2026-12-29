"""Integer checks for g2_adaptive_excursions.md. Run with python -B."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from verify_phase_bands import affine, EXAMPLES
from verify_budget_entropy import powers
from verify_entropy_loss import phase_slots


def partition(w, limit):
    """Ordered leaves. Internal pivots minimize the exact ratio 3^a / 2^i."""
    assert 1 <= limit <= len(w)
    rho = powers(w)
    pending = [(0, len(w))]
    leaves = []
    while pending:
        i, j = pending.pop()
        if j - i <= limit:
            if i and j < len(w):
                assert all(rho[k] > max(rho[i], rho[j]) for k in range(i+1, j))
            leaves.append((i, j))
        else:
            k = min(range(i+1, j), key=rho.__getitem__)
            pending.extend([(k, j), (i, k)])
    return leaves


def tag(v, b=0, h=0, extra=0):
    P, c = affine(v)
    D = 1 << len(v)
    rho = powers(v)
    ratio = max(rho) / rho[-1]
    k = 0
    while 1 << k < 2 * ratio:
        k += 1
    k += extra
    assert Q(1, 1 << k) <= Q(1, 2) / ratio
    return (len(v), v.count('1'), k, (c << k)//D, c % ((1 << b)*3**h))


def label_path(w, bound, b=0, h=0):
    return [(i, j, tag(w[i:j], b, h)) for i, j in partition(w, bound)]


def predicted(tag_e, x):
    ell, a, k, q, _ = tag_e
    den = 1 << (ell+k)
    z = (3**a*x << k) + (q << ell)
    y = (z+den-1)//den
    return y, y*den-z < 1 << ell


def true_path(v, x):
    for b in v:
        if x % 2 != int(b):
            return None
        x = (3**int(b)*x+int(b))//2
    return x


def min_path(v, x):
    # Only parity at the inputs, no parity constraint on the terminal vertex.
    for i, b in enumerate(v):
        if x % 2 != int(b):
            return None
        x = (3**int(b)*x+int(b))//2
        if i+1 < len(v):
            x += (int(v[i+1])-x) % 2
    return x


def check_tree():
    trees = leaves = 0
    for size in range(2, 11):
        for bits in product('01', repeat=size):
            w = ''.join(bits)
            for d in range(1, size+1):
                parts = partition(w, d)
                assert ''.join(w[i:j] for i, j in parts) == w
                assert all(1 <= j-i <= d for i, j in parts)
                trees += 1
                leaves += len(parts)
    print("trees and leaves:", trees, leaves)


def check_labels():
    pairs = lift_tests = 0
    for ell in range(2, 14):
        groups = defaultdict(list)
        for bits in product('01', repeat=ell):
            v = ''.join(bits)
            P, c = affine(v)
            D = 1 << ell
            x = (-c*pow(P, -1, D)) % D or D
            y = true_path(v, x)
            label = tag(v)
            assert y is not None and predicted(label, x) == (y, True)
            groups[label].append((v, x, y))
        for group in groups.values():
            for (v, x, y), (other, xx, yy) in combinations(group, 2):
                pairs += 1
                for candidate, start, end in [(other, x, y), (v, xx, yy)]:
                    for inc in (0, 1, 2):
                        value = min_path(candidate, start+inc)
                        assert value is None or value > end
                        lift_tests += 1
    print("equal-tag pairs and strict lifting tests:", pairs, lift_tests)


def example():
    v, other = "1101110101010", "1110101101010"
    a, c = affine(v)
    b, d = affine(other)
    assert a == b == 3**8 and (c, d) == (12485, 12377)
    assert tag(v, 2, 2) == tag(other, 2, 2) == (13, 8, 4, 24, 29)
    for block in (v, other):
        rho = powers(block)
        assert min(rho[1:-1]) > max(1, rho[-1])
    assert true_path(v, 4955) == 3970
    assert predicted(tag(other), 4955) == (3970, True)
    assert min_path(other, 4955) == 3973
    print("13 bits: exact 3970, alternative minimum 3973")


def greedy_errors(v, x, final_bit):
    errors = []
    for b, following in zip(v, v[1:] + str(final_bit)):
        assert int(b) == x % 2
        u = (3**int(b)*x + int(b))//2
        errors.append((int(following)-u) % 2)
        x = u + errors[-1]
    return tuple(errors), x


def check_error_code():
    tests = 0
    for size in range(1, 11):
        for x in (1, 2, 31, 4955):
            seen = set()
            counts = [0]*(size+1)
            for bits in product('01', repeat=size):
                v = str(x % 2) + ''.join(bits[:-1])
                errors, y = greedy_errors(v, x, int(bits[-1]))
                assert errors not in seen
                seen.add(errors)
                counts[sum(errors)] += 1
                z = x
                for b, e in zip(v, errors):
                    assert z % 2 == int(b)
                    z = (3**(z % 2)*z + z % 2)//2 + e
                assert z == y
                tests += 1
            assert counts == [comb(size, k) for k in range(size+1)]
    print("reversible rounding encodings:", tests)


def check_weighted_cost():
    ref, alt = "1101110101010", "1110101101010"
    _, c = affine(ref)
    checks = 0
    for bits in product((0, 1), repeat=7):
        x = initial = 4955
        rho = Q(1)
        standard = bound = Q(0)
        for i, choose in enumerate(bits):
            v = alt if choose else ref
            r = powers(v)
            errors, x = greedy_errors(v, x, int(i+1 < len(bits)))
            standard += Q(c, 1 << len(v))/r[-1]/rho
            if choose:
                bound += (sum(errors)-Q(1, 2))/(max(r)*rho)
            rho *= r[-1]
        assert x/rho-initial >= standard + bound
        checks += 1
    print("weighted multi-arc checks:", checks)


def check_budget():
    w, n = EXAMPLES[1]
    rho = powers(w)
    _, slots = phase_slots(w, n, 1, 1)
    paid = set()
    extra = Q(0)
    for i, j, r, x, y, charge in (
            (5, 31, 1, 121, 77, Q(64, 243)),
            (0, 32, 2, 47, 119, Q(17179869184, 94143178827)),
            (7, 11, 2, 91, 155, Q(8192, 59049))):
        assert slots[i] == (x, x) and slots[j] == (y, y)
        assert (x-y) % (2 << r) == 0
        assert w[i:i+r+1] != w[j:j+r+1]
        steps = [s+t for s in (i, j) for t in range(r)]
        assert len(set(steps)) == 2*r and paid.isdisjoint(steps)
        paid.update(steps)
        assert charge == 1/max(rho[k+1] for k in steps)
        extra += charge
    cost = sum(1/(3*rho[k]) for k, bit in enumerate(w) if bit == '1')
    V = n/rho[-1]-n
    assert Q(3185, 1000) < cost < V < Q(3769, 1000)
    assert extra > Q(584, 1000) and V-cost < Q(455, 1000)
    assert Q(3185, 1000)+extra > V
    print("54 steps, extra, remaining, overspend (display only):",
          float(extra), float(V-cost), float(cost+extra-V))


def screen(w, x, bound):
    # Use no inner word after forming the labels.
    for i, j, info in label_path(w, bound):
        x, hit = predicted(info, x)
        if not hit:
            return i, j, "miss"
    return x, len(w), "terminal"


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_tree()
    check_labels()
    example()
    check_error_code()
    check_weighted_cost()
    check_budget()
    for i, (w, x) in enumerate(EXAMPLES, 1):
        failed = [screen(w, x, d) for d in (8, 12, 16)]
        assert all(row[2] == "miss" for row in failed)
        print("candidate", i, "first failure at d=8,12,16:", failed)
