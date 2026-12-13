"""G8.1 multi-carry bounds. Use --run to regenerate all three C++ certificates."""
import argparse
from fractions import Fraction as F
import re
from g8_arcs import DEPTHS, run_cpp
from g8_two_sided import LO, HI, c, d

S, R = 75235, 47468
A, Y, B = 15000000, 491520000, 2**32
COST = 2093407
DEPTH = (287,383,433,400)


def regenerate():
    s = run_cpp("g8_two_arcs")
    rows = re.findall(r'(\d+)\.\.(\d+) depth=(\d+)',s)
    assert len(rows) == len(DEPTHS)
    for i,row in enumerate(rows):
        a,b,k = map(int,row)
        assert a == 30000*2**i and b == min(2*a-1,B) and k <= DEPTHS[i]
    assert "covered=4294937297" in s
    s = run_cpp("g8_odd_cost")
    m = re.search(r'starts=(\d+) max_cost=(\d+)',s)
    assert m and int(m[1]) == (Y-A)//2 and int(m[2]) <= COST
    s = run_cpp("g8_three")
    rows = re.findall(r'range=(\d+)\.\.(\d+) starts=(\d+) depths=(\d+),(\d+),(\d+) back=(\d+)',s)
    a,b,n,*depth = map(int,rows[-1])
    assert (a,b,n) == (30000,A-1,A-30000)
    assert all(x <= y for x,y in zip(depth,DEPTH))


def bounds():
    L,U = (S-R*HI)*c,(S-R*LO)*d
    assert 0 < L < U < 1 and R*(S-R*LO) < 1
    m0 = int((1-U)/(3*U))
    assert m0 == 30497 and sum(DEPTHS) == 5310 and Y == 30000*2**14
    # At ordinary first descent below a_i, 3^o < 2^depth.
    odds = [int(k/LO) for k in DEPTHS[14:]]
    assert odds == [228,273,295,268]
    tail = sum(k*(F(1,30000*2**i)-F(1,B)) for i,k in enumerate(odds,14))
    per_arc = tail + F(COST,2**40) + F(1,A)
    kmax = int((3*L-F(R,B))/per_arc)
    assert kmax == 8
    assert F(R,B)+kmax*per_arc < 3*L
    span = sum(DEPTH)+sum(DEPTHS)
    assert span < S
    print('min >=',m0,'and min <',A,'if 1 <= k <=',kmax)
    print('3 ell >',float(3*L),'(display rounded), upper if min >= A:',float(F(R,B)+kmax*per_arc))
    print('fourth carry index <',span,'first three indices <',sum(DEPTH[:3]))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument('--run',action='store_true')
    if parser.parse_args().run:
        regenerate()
    bounds()
