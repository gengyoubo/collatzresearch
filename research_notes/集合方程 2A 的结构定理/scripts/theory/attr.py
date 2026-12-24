"""a-adic attractor L_a: R_n = L_a mod a^n,  R_{n} = {2^{-j}(1 + a r) : r in R_{n-1}}."""
from math import gcd

def ordmod(two, m):
    if m == 1: return 1
    k, x = 1, two % m
    while x != 1:
        x = x * two % m; k += 1
    return k

def phi(m):
    r, n, p = m, m, 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0: n //= p
            r -= r // p
        p += 1
    if n > 1: r -= r // n
    return r

def R(a, n):
    Rs = [{0}]  # mod a^0 = 1
    for k in range(1, n + 1):
        M = a**k; inv2 = pow(2, -1, M); o = ordmod(2, M)
        pw = [pow(inv2, j, M) for j in range(o)]
        prev = Rs[-1]
        new = set()
        for r in prev:
            base = (1 + a * r) % M
            for p in pw:
                new.add(base * p % M)
        Rs.append(new)
    return Rs

if __name__ == "__main__":
    import sys
    for a in [3,5,7,9,11,13,15,17,21,23,31,33,35,43,45,51,63,73,85,91,93,105,127,181]:
        nmax = 3 if a < 60 else 2
        Rs = R(a, nmax)
        fr = [len(Rs[k]) / phi(a**k) for k in range(1, nmax + 1)]
        print(a, "ord_a(2)=", ordmod(2, a), "phi=", phi(a), "density among units mod a^k:", [round(f, 5) for f in fr])
