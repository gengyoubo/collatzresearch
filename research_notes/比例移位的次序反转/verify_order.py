"""Exact finite checks for the proportional-shift order argument."""
from fractions import Fraction as F
from itertools import product, permutations
from math import gcd

a, b = 114208327604, 72057431991
beta = F(b, a)
assert gcd(a, b) == 1 and F(1,2) < beta < F(2,3)


def T(x):
    return (3*x+1)//2 if x%2 else x//2


def transitions():
    # Before the swap, Y = 3^g X + h. Strict reversal requires
    # 3h < 3^g * low_bit - high_bit. This bounds h by 2 when g <= 2.
    found = set()
    for g, low, high, h in product(range(3),range(2),range(2),range(1,4)):
        if (low+h)%2 != high:
            continue
        if 3*h < 3**g * low - high:
            found.add((g,low,high,h))
    assert found == {(2,1,0,1),(2,1,1,2)}
    print('crossing patterns',sorted(found))
    # Check all local positive pairs X up to 10^4 (only possible h).
    counts=[0,0,0]
    for x in range(1,10001):
        for g,h in product(range(3),range(1,4)):
            y=3**g*x+h
            lo,hi=x%2,y%2
            newgap=g+hi-lo
            if T(y)*F(3)**(-newgap) < T(x):
                assert (g,lo,hi,h) in found
                counts[h]+=1
    print('crossings by excess', counts)


def permutations_check():
    for order in permutations(range(3)):
        end=tuple((i-1)%3 for i in order)
        flips=sum((order.index(i)<order.index(j)) != (end.index(i)<end.index(j))
                  for i,j in ((0,1),(1,2),(0,2)))
        assert flips==2
    print('six orderings checked')


def triple_check():
    # For both columns, a third height above the high row or below the
    # low row would give width >=3. Its scaled value is 0 or 2 mod 3.
    for delta in [2,-1]:
        for c in [0,2]:
            vals=(0,delta,c)
            for i in range(3):
                # Integer AP requires divisibility by 3 of the total.
                assert (sum(vals)-3*vals[i])%3 != 0
    print('both columns exclude all three AP centers')


def local_witness():
    # Relative heights, at times -1,0,1,2. Exact width on these columns.
    xs=[14,7,11,17]
    ys=[43,65,98,49]
    for seq in (xs,ys):
        assert list(map(T,seq[:-1]))==seq[1:]
        assert all(x%3 for x in seq)
    heights=[]
    for seq,h in ((xs,beta),(ys,1+beta)):
        for x in seq:
            heights.append(h)
            h += (x%2)-beta
    assert max(heights)-min(heights)==3-beta
    assert ys[1]>9*xs[1] and ys[2]<9*xs[2]
    print('short-segment width',3-beta)
    print('three-copy width threshold',3-beta+F(1,a),float(3-beta+F(1,a)))


if __name__=='__main__':
    transitions()
    permutations_check()
    triple_check()
    local_witness()
