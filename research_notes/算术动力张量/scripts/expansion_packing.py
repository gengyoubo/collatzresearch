"""Expansion / packing (F > G) experiments on the rational cycle x_i = c(sigma^i w)/D.

P1 3-adic law: v_3(x_i - x_j) vs number of 1s in the longest common *suffix* (past) of the
   two cyclic positions (backward LCP), and the 2-adic law v_2 = forward LCP.
P2 tree blindness: the preimage tree of P_w (branch (2y-1)/3 iff 3-adically integral) has the
   same branching as for any 3-adic point with the same residues; count nodes at depth h and
   compare with the box 2^h (density decay (2/3)^h-ish).
P3 packing bound L(w) = max over pairs |x_i-x_j| >= 2^{fLCP} 3^{#1 in bLCP}, log2 L vs log2 S,
   for random words and for low-entropy subshift words (random concatenations of two blocks).
"""
import random
from fractions import Fraction
from math import log2, log
random.seed(5)


def cval(w):
    c, b = 0, 0
    for i in range(len(w) - 1, -1, -1):
        if w[i]:
            c += 3 ** b * 2 ** i
            b += 1
    return c


def orbit(w):
    S, R = len(w), sum(w)
    D = 2 ** S - 3 ** R
    return [Fraction(cval(w[i:] + w[:i]), D) for i in range(S)]


def vp(fr, p):
    n = fr.numerator
    if n == 0:
        return 10 ** 9
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v


def flcp(w, i, j, cap):
    S = len(w); L = 0
    while L < cap and w[(i + L) % S] == w[(j + L) % S]:
        L += 1
    return L


def bones(w, i, j, cap):
    """# of 1s in the longest common suffix ending just before positions i and j."""
    S = len(w); L = ones = 0
    while L < cap and w[(i - 1 - L) % S] == w[(j - 1 - L) % S]:
        ones += w[(i - 1 - L) % S]; L += 1
    return ones


# P1
eq3 = ge3 = tot = eq2 = 0
for _ in range(400):
    S = random.randint(4, 24)
    w = [random.randint(0, 1) for _ in range(S)]
    R = sum(w)
    if R == 0 or R == S:
        continue
    X = orbit(w)
    for _ in range(8):
        i, j = random.randrange(S), random.randrange(S)
        if X[i] == X[j]:
            continue
        tot += 1
        b = bones(w, i, j, 10 * S)
        v3 = vp(X[i] - X[j], 3)
        eq3 += v3 == b
        ge3 += v3 >= b
        eq2 += vp(X[i] - X[j], 2) == flcp(w, i, j, 10 * S)
print(f'P1 v2 = forward LCP: {eq2}/{tot};  v3 = #1s in backward LCP: {eq3}/{tot};  v3 >= it: {ge3}/{tot}')

# P2 tree density (independent of the cycle: integer tree of a typical node)
def tree_count(y, h):
    level = [y]; total = 1
    for _ in range(h):
        nxt = []
        for v in level:
            nxt.append(2 * v)
            if (2 * v - 1) % 3 == 0 and v > 2:
                nxt.append((2 * v - 1) // 3)
        level = nxt; total += len(level)
    return len(level)
print('P2 backward tree of y=11: nodes at depth h vs 2^h (box) ratio')
print('   ' + ' '.join(f'h={h}:{tree_count(11, h)}/{2 ** h}={tree_count(11, h) / 2 ** h:.3g}' for h in (5, 10, 15, 20)))

# P3 packing
def packing(w):
    S = len(w); best = 0.0
    for i in range(S):
        for j in range(i + 1, S):
            val = flcp(w, i, j, 3 * S) + log2(3) * bones(w, i, j, 3 * S)
            best = max(best, val)
    return best

def subshift_word(S, blocks):
    w = []
    while len(w) < S:
        w += random.choice(blocks)
    return w[:S]

blocksA = [[1, 0, 1, 1, 0, 1, 0, 0], [1, 1, 0, 1, 0, 1, 0, 0]]  # entropy 1 bit / 8 letters
print('P3 log2(packing bound) / log2 S')
for S in [64, 128, 256, 512]:
    rnd = [packing([random.randint(0, 1) for _ in range(S)]) for _ in range(6)]
    sub = [packing(subshift_word(S, blocksA)) for _ in range(6)]
    print(f'  S={S}: random {sum(rnd) / 6 / log2(S):.2f}   low-entropy subshift (h=1/8 bit) {sum(sub) / 6 / log2(S):.2f}')
