"""G2.2' whole-window bound. Every comparison in the certificates is integral."""
from fractions import Fraction

B = 1 << 25
Q, A, U = 10**12, 1584962500721, 1584962513297


def cap(s, r):
    c = 0
    for i in range(r):
        c = 3*c + (1 << (i*s//r))
    return c


def score(word, length, s, r):
    # Returns 2r * 2^length times the piecewise linear upper bound on F.
    # Bit zero comes first. Including the last endpoint matters.
    assert r < s < 2*r
    h = 0
    odd = []
    minimum = 0
    for t in range(length):
        if (word >> t) & 1:
            odd.append(h)
            h += s
        h -= r
        minimum = min(minimum, h)
    value = 0
    for height in odd:
        q, v = divmod(height-minimum, r)
        assert q <= length
        value += (2*r-v) << (length-q)
    return value


def partition(length, s, r, a, b):
    # Energy (a*F + b*number_of_ones)/4. Round 2^energy up by chords.
    d = 2*r << length
    z = 0
    for word in range(1 << length):
        num = a*score(word, length, s, r) + b*word.bit_count()*d
        q, v = divmod(num, 4*d)
        z += (4*d+v) << q
    return z, 4*d


def smoke():
    total = 0
    for s in range(3, 12):
        for w in range(1, 1 << s):
            r = w.bit_count()
            if not (r < s < 2*r and 3**r < 1 << s):
                continue
            c = h = 0
            for t in range(s):
                if (w >> t) & 1:
                    c = 3*c + (1 << t)
                    h += s
                h -= r
                if h < 0:
                    break
            else:
                assert c <= cap(s, r)
                for length in range(1, s+1):
                    d = 2*r << length
                    value = sum(score((w | (w << s)) >> t, length, s, r)
                                for t in range(s))
                    assert value*(1 << s) >= 3*length*c*d
                    total += 1
    return total


def main():
    pairs = [(r, U*r//Q) for r in range(1, 29208)
             if r*(Q*(U*r//Q)-A*r) >= 3*Q]
    assert pairs == [(28542, 45238), (29207, 46292)]
    for (r, s), expected in zip(pairs, [32525517, 41964857]):
        D = (1 << s)-3**r
        assert cap(s, r)//D == expected
        print('R, S, floor(cap/D)', r, s, expected)
    assert 576736*(r << s) < 3*B*D*10**6 < 576737*(r << s)
    for length, a, b, top, bottom in [(15, 6, 1, 23832, 10553),
                                      (16, 7, 0, 24179, 10188)]:
        num, den = partition(length, s, r, a, b)
        # log2 Z < top/1000 and E energy > bottom/1000.
        assert num**1000 < (den**1000 << top)
        assert 1000*length*(a*3*B*D + b*(r << s)) > bottom*4*(s << s)
        print('L, Z upper, H strictly below', length, num, '/', den,
              Fraction(top-bottom, 1000))
    print('Small anchored word/window checks:', smoke())


if __name__ == '__main__':
    main()
