"""Exact necessary tests for a nontrivial positive shortcut Collatz cycle."""
from itertools import product
from math import log2
from collections import Counter
import sys


def affine(w):
    # 2^length * end = A * start + C
    a, c, t = 1, 0, 1
    for bit in w:
        if bit == "1":
            a, c = 3*a, 3*c+t
        t *= 2
    return a, c, t


def window(w, i, k):
    s = len(w)
    z = w[i:]+w[:i]
    a, c, t = affine(z[:k])
    b, d, u = affine(z[s-k:])
    x = -c*pow(a, -1, t) % t
    y = d*pow(u, -1, b) % b
    return x+t*((y-x)*pow(t, -1, b) % b), t*b


def inspect(w, k):
    if set(w) != set("01") or not 1 <= k <= len(w):
        raise ValueError("Use a mixed binary word and 1 <= k <= length")
    s, r = len(w), w.count("1")
    delta = 2**s-3**r
    if delta <= 0:
        return {"excluded": True, "reason": "nonpositive gap"}
    # log(1+x) >= 2x/(2+x) and log(1+x) < x
    cap = (r*(2**s+3**r)-1)//(6*delta)
    starts = [i for i in range(s) if w[i-1]=="0" and w[i]=="1"]
    candidates = []
    for i in starts:
        if w[(i+1)%s] == "0":  # T^2(n) < n for n > 1
            continue
        x, mod = window(w, i, k)
        lo = 3+(x-3)%mod
        if lo <= cap:
            candidates.append((i, lo, mod))
    blocks = Counter((w*4)[i:i+4] for i in range(s))
    return dict(H4_per_bit=sum(n*log2(s/n) for n in blocks.values())/(4*s),
                count1010=blocks["1010"], cap=cap, possible_minima=candidates,
                excluded=not candidates)


def check():
    tests = 0
    for s in range(2, 11):
        for bits in product("01", repeat=s):
            w = "".join(bits)
            if len(set(w)) < 2:
                continue
            a, c, t = affine(w)
            gap = t-a
            if gap <= 0:
                continue
            for i in range(s):
                _, num, _ = affine(w[i:]+w[:i])
                for k in {1, s//2, s}:
                    x, mod = window(w, i, k)
                    assert (num-gap*x) % mod == 0
                    tests += 1
            if c % gap == 0 and c//gap > 1 and w != "10"*(s//2):
                # Exclude rotations of the trivial cycle as well.
                if any(w[j]==w[j-1] for j in range(s)):
                    assert not inspect(w, s)["excluded"]
    print(tests, "window congruences verified")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    else:
        print(inspect(sys.argv[1], int(sys.argv[2])))
