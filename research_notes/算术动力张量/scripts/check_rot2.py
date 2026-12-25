# -*- coding: utf-8 -*-
import math, random
L23 = math.log(3,2)
def c_of(ones,R): return sum(3**(R-1-k)*(1<<j) for k,j in enumerate(ones))
rng = random.Random(3)
stat = {k:0 for k in ['n','lo','up','xmin','eps1_up','argmin_is_one']}
for _ in range(3000):
    S = rng.randint(6, 34); R = rng.randint(2, S-1)
    D = 2**S - 3**R
    if D <= 1: continue
    eps = S - R*L23
    ones = sorted(rng.sample(range(S), R)); w=[0]*S
    for j in ones: w[j]=1
    stat['n'] += 1
    d = [ones[k]-(k+1)*L23 for k in range(R)]
    Lam = sum(2**(dk-max(d)) for dk in d)
    cs = [c_of([t for t,b in enumerate(w[p:]+w[:p]) if b], R) for p in range(S)]
    p0 = min(range(S), key=lambda p: cs[p])
    if w[p0] == 1: stat['argmin_is_one'] += 1
    Lw = min(cs)/3**R
    if Lw < 1/3 - 1e-12: stat['lo'] += 1
    if Lw > (1/3)*(2**eps)*Lam + 1e-9: stat['up'] += 1
    if abs(min(cs)/D/(Lw/(2**eps-1)) - 1) > 1e-8: stat['xmin'] += 1
    if eps < 1 and Lw > (2/3)*Lam + 1e-9: stat['eps1_up'] += 1
print(f"samples                                   : {stat['n']}")
print(f"argmin over rotations sits on a '1'       : {stat['argmin_is_one']}/{stat['n']}")
print(f"L(w) < 1/3  violations                    : {stat['lo']}")
print(f"L(w) > (1/3)2^eps*Lambda violations       : {stat['up']}")
print(f"L(w) > (2/3)Lambda when eps<1, violations : {stat['eps1_up']}")
print(f"x_min = L/(2^eps-1) mismatches            : {stat['xmin']}")
