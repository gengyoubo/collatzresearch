"""两个进位位置的有限下降检验。python -B g8_arcs.py --run 编译并重跑两份证书。
默认只检查界和已记录的证书汇总值。仅用 Python 标准库与本项目的有理数界。
"""
import argparse
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import tempfile
import sys
from g8_two_sided import LO, HI, c, d, screen

# c < ln(2) < d. Rows 2 through 4 use the external delay bound.
ROWS = [
    (75235, 47468, 50508, 31867, (1,)),
    (102225496, 64497107, 85137581, 53715833, (1, 2)),
    (187363077, 118212940, 85137581, 53715833, (1,)),
    (114208327604, 72057431991, 103768467013, 65470613321, (1,)),
    (12587715785705330118969, 7941964418702608664581,
     12261796429850908150604, 7736332199829210068325, (1, 2)),
]
DEPTHS = [135,135,131,174,199,231,226,304,302,299,315,376,
          399,394,362,434,469,425]
BACK_SMALL = 301
BACK_LARGE = 291
DEPTH_LARGE = 568


def run_cpp(stem):
    source = Path(__file__).resolve().with_name(stem + '.cpp')
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / (stem + ('.exe' if sys.platform == 'win32' else ''))
        subprocess.run(['g++','-Wall','-Wextra','-O3','-std=c++17','-fopenmp',
                        str(source),'-o',str(exe)], check=True)
        out = subprocess.check_output([str(exe)], text=True)
    print(out, end='')
    return out


def verify_cpp():
    s = run_cpp('g8_two_arcs')
    rows = re.findall(r'(\d+)\.\.(\d+) depth=(\d+) high=(\d+) back=(\d+)',s)
    assert len(rows) == len(DEPTHS)
    for i, row in enumerate(rows):
        a,b,k,_,back = map(int,row)
        assert a == 30000*(2**i) and b == min(2*a-1,2**32)
        assert k <= DEPTHS[i] and back <= BACK_SMALL
    assert 'covered=4294937297' in s
    s = run_cpp('g8_min_sieve')
    assert 'residues dropped=264910870 retained=3524586' in s
    assert 'retained starts=13129712317 high successors=3691466' in s
    m = re.search(r'depth=(\d+) back=(\d+)',s)
    assert int(m[1]) <= DEPTH_LARGE and int(m[2]) <= BACK_LARGE


def bounds():
    for i,(S,R,u,v,js) in enumerate(ROWS):
        assert S*v-R*u == 1
        assert 0 < S-R*HI and R*(S-R*LO) < 1
        assert screen(S,R) == {j:([(u-j+1,v)] if j in js else []) for j in (1,2)}
        gaps = [min(u-j,S-u+j-2) for j in js]
        L,U = (S-R*HI)*c, (S-R*LO)*d
        # exp(U)-1 <= U/(1-U), 1-exp(-x) >= x/(1+x)
        lower = int((1-U)/(3*U))
        upper = int(1/(6*(L/(1+L))*(c/(R+c))))
        print('S', S, 'ordinary gaps >=', min(gaps), 'm in', lower, upper)
        if i == 0:
            assert lower >= 30000
            tail = sum(F(k,30000*2**i) for i,k in enumerate(DEPTHS) if i>=12)
            rhs = F(R,2**32)+2*tail
            assert 3*L > rhs
            assert 30000*2**12 == 122880000
            assert max(DEPTHS[:12]) < min(gaps)
            assert sum(DEPTHS)+BACK_SMALL <= min(gaps)
            print('  local certificate:',float(3*L),'>',float(rhs))
        elif i <= 3:
            # External input: unaccelerated delay <= 2500 up to 10^18.
            assert lower >= 30000000
            assert DEPTH_LARGE < min(gaps)
            assert BACK_LARGE+2500 <= min(gaps)
            print('  under external delay bound: m > 10^12 required')
            if i <= 2:
                rhs = F(R,10**18)+F(2002,10**12)
                assert 3*L > rhs
                print('  conditional exclusion:',float(3*L),'>',float(rhs))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('必须启用 Python 断言')
    args = argparse.ArgumentParser()
    args.add_argument('--run',action='store_true')
    if args.parse_args().run:
        verify_cpp()
    bounds()
