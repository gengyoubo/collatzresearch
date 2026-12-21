from math import comb
# Assumes all odd points >= 2**71 and q=1.
v = 0
for s in range(1, 501):
    cap = 8 * 3**s // 9
    for j in range(max(s, 71), 501):
        n = min(comb(j-1, s-1), cap)
        v += n << (500-j)
        cap -= n
        if not cap:
            break
assert 100*v < 181*2**500
assert 150000*981**501 < 19*1000**501
print(v/2**500)
