"""Exact checks for the dual-number obstruction and two-period family."""
from math import gcd
from g7_resultant import triangle
from g7_three_cuts import primitive, rem, denom


def dual_value(coeff, t, p):
    """Horner evaluation at t + eps over F_p[eps]/(eps^2)."""
    v = d = 0
    for c in reversed(coeff):
        v, d = (v*t+c) % p, (v+d*t) % p
    return v, d


def divided_value(coeff, a, b):
    """Homogeneous value b^degree P(a/b), including leading zeros."""
    val, power = 0, 1
    for c in reversed(coeff):
        val = a*val + c*power
        power *= b
    return val


def tail(length, ones):
    if length == 0:
        assert ones == 0
        return ""
    return "".join(str((i+1)*ones//length-i*ones//length) for i in range(length))


def jet_example(N, L=14, r=8):
    # Two adjacent modified blocks among N, each of size L and weight r.
    assert N % 10 == 0
    assert (L+r)%4==2 and L<2*r
    a, b = 2**L, 3**r
    base = "10" + tail(L-2, r-1)
    changed = "01" + base[2:]
    w = changed*2 + base*(N-2)
    assert primitive(w)
    P = [rem(changed)]*2 + [rem(base)]*(N-2)
    D = [-1]+[0]*(N-1)+[1]
    t = a*pow(b, -1, 5) % 5
    assert t == 4 and sum(c*(-1)**i for i, c in enumerate(P)) == 0
    assert dual_value(D, t, 5) == (0, 0)
    assert dual_value(P, t, 5) == (0, pow(3, r-1, 5))
    assert rem(w) == divided_value(P, a, b)
    assert denom(w) == divided_value(D, a, b)
    q = denom(w)//gcd(denom(w), rem(w))
    assert q % 5 == 0
    return q


def grid(m, n, L, r):
    """Use two independent copies of 10 -> 01 in each block."""
    N = m*n
    assert gcd(m,n)==1 and min(m,n)>1
    a, b = 2**L, 3**r
    assert N*L == (3**(N*r)).bit_length() and L < 2*r
    h = (L-1)//2
    j = r//2
    U = "10" + tail(h-2, j-1)
    V = "10" + tail(L-h-2, r-j-1)
    A, B = [U, "01"+U[2:]], [V, "01"+V[2:]]
    cells = [A[int(i%m==0)] + B[int(i%n==0)] for i in range(N)]
    w = "".join(cells)
    assert primitive(w)
    c0, u, v = rem(U+V), 3**(r-1), 2**h * 3**(r-j-1)
    coeff = [rem(cell) for cell in cells]
    assert all(c == c0 + u*(i%m==0) + v*(i%n==0) for i,c in enumerate(coeff))
    D = a**N - b**N
    C = divided_value(coeff, a, b)
    assert D == denom(w)
    if len(w) <= 5000:
        assert C == rem(w)
    E = (a**m-b**m)//(a-b)
    F = (a**n-b**n)//(a-b)
    M = (a-b)*E*F
    K, remainder = divmod(D, M)
    T = c0*E*F + u*b**(m-1)*F + v*b**(n-1)*E
    assert not remainder and K*T == C and gcd(E,F)==gcd(T,E*F)==1
    G = gcd(C,D)
    q = D//G
    # (z-1)T(z)-c0*(z-1)*E_m(z)*E_n(z), cleared by b^n, n>m.
    assert n > m
    compressed = u*(a**n-b**n) + v*b**(n-m)*(a**m-b**m)
    assert (a-b)*T-c0*M == b**(m-1)*compressed
    assert gcd(T,M) == G//K and compressed % (G//K)==0
    assert (a-b) % (G//K)==0
    assert q % (E*F)==0 and M % q == 0
    assert a**(m+n-2) <= q <= M < a**(m+n)
    assert m*G >= a**(N-m-n+1)
    # Use a rotation with two adjacent odd steps for H.
    start = w.index("11")
    rot = w[start:]+w[:start]
    pos = [i for i,c in enumerate(rot) if c=="1"]
    gaps = tuple(y-x for x,y in zip(pos,pos[1:]+[len(w)]))
    H = triangle(gaps)
    assert H in (G, 5*G) and H<D
    print(f"{m:2} {n:2} {L:4} {r:4} {N*L:7} {G.bit_length()-1:7} "
          f"{q.bit_length()-1:6} {H.bit_length()-1:7} {(H.bit_length()-1)/len(w):.5f}")


if __name__ == "__main__":
    assert 395 % 25 == 20 and 395**2 % 25 == 0 and 5*395 % 25 == 0
    assert (1805 + 6*395) % 25 == 0
    for N in range(10,101,10):
        jet_example(N)
    assert (3**410).bit_length() == 650
    jet_example(10,65,41)
    print("Eleven first-order tests passed")
    print(" m  n    L    r       S    lg G   lg q    lg H floor(lg H)/S")
    for m,n,L,r in ((2,3,8,5),(3,4,8,5),(4,5,46,29),(5,6,65,41),(7,8,65,41),
                    (10,11,317,200),(13,14,401,253),(17,18,485,306)):
        grid(m,n,L,r)
