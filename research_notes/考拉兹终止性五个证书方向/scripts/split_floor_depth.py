"""Context splitting to depth k adds a floor: an odd step on n = r (mod 2^k) fires only
if n >= 2^k + r (the k binary digits below the leading 1 must exist).  For 3x+d,
find the cycles (T_d(n) = n/2 or (3n+d)/2, start <= N) and the least k such that the
depth-k split system T_d^{odd/2^k} has no cycle (every cycle contains an odd n < 2^k + (n mod 2^k),
i.e. an odd element n < 2^(k+1) with n < 2^k + n mod 2^k  <=>  n < 2^(k+1) and bit k of n is 0... computed directly)."""
import json, sys

def cycles(d, N=200000, big=10**15):
    cyc, done = set(), set()
    for n0 in range(1, N + 1):
        seen, path, n = {}, [], n0
        while n not in done and n not in seen and n < big:
            seen[n] = len(path); path.append(n)
            n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
            if n == 0: break
        if n in seen:
            c = path[seen[n]:]; m = min(c)
            i = c.index(m); cyc.add(tuple(c[i:] + c[:i]))
        done.update(path)
    return sorted(cyc, key=lambda c: c[0])

def killed(c, k):
    return any(n % 2 == 1 and n < 2 ** k + (n % 2 ** k) for n in c)

out = []
for d in (1, -1, 5, -5, 7, 11, 13, 17):
    cs = cycles(d)
    ks = [min(k for k in range(1, 64) if killed(c, k)) for c in cs]
    rec = {'d': d, 'cycles': [(c[0], len(c), max(c)) for c in cs], 'k_needed_each': ks,
           'k_all': max(ks) if ks else 0}
    print(json.dumps(rec)); out.append(rec)
json.dump(out, open('split_floor_depth_out.json', 'w'), indent=1)
