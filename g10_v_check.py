"""G10-V.md 有限复核。只用标准库，运行 python -B g10_v_check.py。"""
from math import exp, fsum, isclose, log, log2

P = log(2, 3)
H = -P * log2(P) - (1-P) * log2(1-P)
A = log(P/(1-P), 3)
LAM = 3/7 * log(1 + (1-4*P/3)/(2*P))
C = 4 * (8/3)**A / (1 - 2**(H-1))


def check_prefixes(limit=16):
    """包含未闭合的整数前缀。整除和截断比较全部按整数做。"""
    count = 0
    for t in range(1, limit+1):
        seen = set()
        for x in range(1 << t, 2 << t):
            n, power, word = x, 1, 0
            for j in range(t):
                bit = n & 1
                word |= bit << j
                n = (3*n+1)//2 if bit else n//2
                if bit:
                    power *= 3
                scaled = n << (j+1)
                assert 0 <= 3*(scaled-power*x) <= power*((2 << j)-1)
                assert 3*scaled <= 7*(1 << t)*power <= 7*scaled
                assert n//power == x >> (j+1)
            assert power <= n < 2*power and 3*scaled <= 4*power*x
            assert word not in seen
            seen.add(word)
            count += 1
        assert len(seen) == 1 << t
    return count


def check_walk():
    """按时刻与奇数输入数合并路径，验证第 3 节带权期望及越界截断。"""
    cases = 0
    for start in (0, .01, .5, 1, 1.222, 2, 5, 13):
        dist = {0: 1.0}
        for t in range(256):
            nxt = {}
            for r, mass in dist.items():
                z = start + r/P - t
                u = 2**(-z)
                bonus = exp(7*LAM*u/3)
                assert (1-P)*(1-u)+P*bonus*(1-u/3) <= 1-u/2+1e-13
                assert isclose(t*(-H)+A*(r/P-t),
                               r*log2(P)+(t-r)*log2(1-P), abs_tol=1e-12)
                for bit, factor in ((0, 1-P), (1, P*bonus)):
                    s = r+bit
                    if start+s/P >= t+1:
                        nxt[s] = nxt.get(s, 0.0) + mass*factor
            dist = nxt
            expectation = fsum(v*(1-2**(t-start-r/P)) for r, v in dist.items())
            assert expectation <= 1-2**(-start-1)+1e-11
            assert fsum(dist.values()) <= 2+1e-11
            cases += 1
    return cases


def check_bands():
    """式 (9) 的单步损失和全路径上界。逐层遍历实际整数起点。"""
    checks = 0
    for width in (0, 0.5, 1, 2.5, 4, 7, 15, 100):
        s = 1/(width+2)
        g = (1-P)*2**s+P*(2/3)**s-1
        bonus = 1+g/(4*P)
        assert bonus > 1
        for j in range(2001):
            u = 2**(-j/1000)
            even = 1-2**s*u/2
            odd = 1-(2/3)**s*u/2
            lhs = (1-P)*even+P*odd*(bonus if j <= 1000 else 1)
            assert lhs <= 1-u/2+1e-12
            checks += 1
        for m in (3, 27, 63, 129, 1021):
            k = m.bit_length()-1
            for t in range(k, 15):
                total = 0.0
                for x in range(m | 1 if t == k else (1 << t)+1, 2 << t, 2):
                    if x > m*2**width:
                        break
                    n, visits = x, 0
                    for j in range(t):
                        visits += j < k and n % 2 and n <= m*2**width
                        n = (3*n+1)//2 if n & 1 else n//2
                        if n < m:
                            break
                    else:
                        total += (n/x)**A * bonus**visits
                assert total <= 2*(4/3)**A * 2**(H*t)
                checks += 1
    return checks


def check_window(ns, q):
    """仅核对 q 齐次的部分，不能把 (6) 直接用于 q>1。"""
    m, s = min(ns), len(ns)
    v = [m/n if n & 1 else 0.0 for n in ns]
    total = fsum(v)
    gap = s*log(2) - sum(n & 1 for n in ns)*log(3)
    assert 3*m*gap/q <= total+1e-8
    assert total <= (3*m/q+1)*gap+1e-8
    assert fsum(m/n for n in ns) <= 2*total+1e-10
    for k in {max(1, m.bit_length()-1), 1, 3, s+2}:
        corr = [fsum(x*v[(i+j) % s] for i, x in enumerate(v)) for j in range(k)]
        windows = [fsum(v[(i+j) % s] for j in range(k)) for i in range(s)]
        energy = fsum(w*w for w in windows)/k
        triangular = corr[0]+2*fsum((1-j/k)*corr[j] for j in range(1, k))
        assert isclose(energy, triangular, rel_tol=1e-12)
        assert k*total**2/s <= energy+1e-9
        assert energy <= 2*fsum(x*w for x, w in zip(v, windows))+1e-9


def check_cycles():
    count = longest = 0
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        seen = set()
        for start in range(1, 1001):
            path, n = {}, start
            while n not in path and n not in seen and len(path) < 5000:
                path[n] = len(path)
                n = (3*n+q)//2 if n & 1 else n//2
            if n in path:
                ns = list(path)[path[n]:]
                check_window(ns, q)
                count += 1
                longest = max(longest, len(ns))
            seen.update(path)
    return count, longest


if __name__ == "__main__":
    print(f"h={H:.10f}, lambda={LAM:.10f}, C={C:.8f}")
    print(f"rho>=1/4: exponent >= {1/(H-LAM/(8*log(3))):.10f}")
    print("integer prefixes checked:", check_prefixes())
    print("weighted walk horizons checked:", check_walk())
    print("variable band checks:", check_bands())
    print("3x+q window checks (cycles, longest S):", check_cycles())
