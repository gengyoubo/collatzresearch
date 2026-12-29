"""Part XXI. Exact budget and history certificates. Run with python -B."""
from fractions import Fraction as Q
import verify_entropy_loss as el
from verify_phase_bands import height_ok, bits, residue

W = '11111010110111101011101010011111000110111011110101110001010010'


def powers(w):
    rho = [Q(1)]
    for bit in w:
        rho.append(rho[-1]*3**int(bit)/2)
    return rho


def free_slots(w, f, h):
    M = (1 << f)*3**h
    return M, [(residue(w, i, f, h) or M, None) for i in range(len(w))]


def projection(w, n, M, slots, end):
    # End is an upper bound in n + M Z. No upper bound on internal
    # phases in the free version, except that implied by the budget.
    assert (n-end) % M == 0 and (n-slots[0][0]) % M == 0
    lo = [n]
    for i in range(1, len(w)):
        a, _ = slots[i]
        v = (3**int(w[i-1])*lo[-1]+1)//2
        lo.append(max(a, v+(a-v) % M))
    hi = [end]
    for i in reversed(range(len(w))):
        a, cap = slots[i]
        v = 2*hi[-1]//3**int(w[i])
        b = v - (v-a) % M
        hi.append(b if cap is None else min(b, cap))
    ans = list(zip(lo, hi[::-1]))
    if any(a > b for a, b in ans):
        return None
    ans[0] = n, n
    return ans


def ordered_path(w, n, M, slots, separate):
    x, seen, out = n, set(), []
    for i, b in enumerate(w):
        a, cap = slots[i]
        assert x >= a and (x-a) % M == 0
        if separate:
            while x in seen:
                x += M
        assert cap is None or x <= cap
        out.append(x)
        seen.add(x)
        assert x % 2 == int(b)
        v = (3**int(b)*x+int(b))//2
        x = v + (slots[(i+1) % len(w)][0]-v) % M
    return out+[x]


def ratio(w, M, allowed, k):
    return el.certificate(w, el.groups(allowed, M), M, k)[0]


def arc_bound(w, n, M, slots, k):
    # Conditional on no overrun. Use nondecreasing heights within each
    # same-residue subsequence up to the first possible downward jump.
    rho = powers(w)
    U = n/rho[-1]
    S = len(w)
    hist = [(w+w)[S+i-k:S+i] for i in range(S)]
    low = [Q(n)]*(S+1)
    for i in range(S):
        low[i+1] = max(low[i+1], low[i]+int(w[i])/(3*rho[i]))
        last, changes, valid = i, 0, True
        for j in range(i+1, S):
            if (slots[i][0]-slots[j][0]) % M:
                continue
            # The two endpoints by themselves also form a valid group.
            if (rho[i]-rho[j])*U < M and hist[i] != hist[j]:
                low[j] = max(low[j], (rho[i]*low[i]+M)/rho[j])
            if not valid or (rho[last]-rho[j])*U >= M:
                valid = False
                continue
            changes += int(hist[j] != hist[last])
            low[j] = max(low[j], (rho[i]*low[i]+M*changes)/rho[j])
            last = j
    return low[-1]-n


def check():
    w, n = W, 31
    S, R = len(w), w.count('1')
    assert (S, R) == (62, 39) and 8*3**(R*R) < 1 << (R*S)
    assert all(S*w[:i].count('1') >= R*i for i in range(S+1))
    assert w not in (w+w)[1:-1] and height_ok(w, n)
    assert 0 < 2*n < R*R and bits(n, 11) == w[:11] and (R*R-1).bit_length() == 11
    M, bands = el.phase_slots(w, n, 1, 1)
    assert ratio(w, M, bands, S) == 1
    assert (bands[8], bands[35]) == ((91, 91), (85, 91))
    assert ordered_path(w, n, M, bands, False)[-1] == n
    assert [w[i-2:i] for i in (8, 35)] == ['10', '00']
    rho = powers(w)
    V = n/rho[-1]-n
    assert w[:5] == '1'*5 and (rho[8]-rho[35])*(n+V) < M
    short = (rho[8]*(n+1-Q(2, 3)**5)+M)/rho[35]-n
    assert short > V
    dp = arc_bound(w, n, M, bands, 2)
    assert dp >= short
    print('62 steps, V, conditional short proof, conditional DP:', *map(float, (V, short, dp)))
    _, free = free_slots(w, 1, 1)
    for end in (31, 37, 43):
        proj = projection(w, n, M, free, end)
        assert proj is not None
        print('cap', end, 'phases', proj[8], proj[35], 'ratio k=2', ratio(w, M, proj, 2))
        if end < 43:
            assert proj[8] == proj[35] == (91, 91)
        else:
            assert ratio(w, M, proj, S) == 1
    path = ordered_path(w, n, M, free, True)
    assert path[-1] == 43 and len(set(path[:-1])) == S
    assert all(path[i]*rho[i+1] <= path[i+1]*rho[i] for i in range(S))
    print('free optimum', float(43/rho[-1]-n), 'extra', float(12/rho[-1]))

    # Counterexample D. The surrogate uses one positive error, not a true orbit.
    w, n = el.EXAMPLES[3]
    M, slots = el.phase_slots(w, n, 1, 1)
    path = ordered_path(w, n, M, slots, False)
    assert path[-1] == n and len(set(path[:-1])) == len(w)
    err = [path[i+1]-el.step(path[i]) for i in range(len(w))]
    assert [(i, v) for i, v in enumerate(err) if v] == [(33, 3)]
    proj = projection(w, n, M, slots, n)
    assert ratio(w, M, proj, len(w)) == 1
    assert arc_bound(w, n, M, slots, len(w)) <= n/powers(w)[-1]-n
    print('D:', len(set(path[:-1])), 'distinct representatives, end', path[-1])


if __name__ == '__main__':
    check()
