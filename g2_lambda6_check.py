# Exact integer certificate for the finite sum and geometric tail.

J = 500
total = 0
for s in range(1, J + 1):
    remaining = 4 * 3**(s - 1)
    count = 1
    for j in range(s, J + 1):
        take = min(remaining, count)
        total += take << (J - j)
        remaining -= take
        if not remaining:
            break
        count = count * j // (j - s + 1)
assert total < 16 * 2**J
assert 27 * 1000**5 < 32 * 981**5
assert 5**5 * 8 * 1000**5 < 4**5 * 27 * 981**5
assert 30000 * 981**501 < 19 * 1000**501
print(total / 2**J)
