"""G8.1 双向逼近筛查。全部判定使用整数或有理数，浮点数仅供显示。"""
from fractions import Fraction as F
from math import gcd
from g8_small_gap import pairs, matches, orbit


def log_interval(t, n=64):
    """ln((1+x)/(1-x)), x=1/t。用几何级数控制正尾项。"""
    x = F(1,t)
    s = sum(2*x**(2*k+1)/(2*k+1) for k in range(n))
    return s, s+2*x**(2*n+1)/((2*n+1)*(1-x*x))


a, b = log_interval(5)
c, d = log_interval(3)
LO, HI = 1+a/d, 1+b/c


def farey(limit):
    """枚举夹住 α 的行列式为 1 的分数对，直至下一中项分母越界。"""
    a, b, p, q = 1, 1, 2, 1
    while True:
        assert p*b-q*a == 1
        yield a,b,p,q
        if b+q > limit:
            break
        if a+p < (b+q)*LO:
            a,b = a+p,b+q
        elif a+p > (b+q)*HI:
            p,q = a+p,b+q
        else:
            raise ArithmeticError('需要更高的对数精度')


def test(S,R,u,v,j):
    """返回端点界是否通过。大参数若落在待定带中就明确报错。"""
    h = u-(j-1)
    if not (1 <= v <= h < S and v <= R and R-v <= S-h):
        return False
    x,y = S-R*HI,S-R*LO
    z,w = v*LO-u,v*HI-u
    if w <= 0:
        return False
    if z > 0:
        if w < (x if j==1 else x*(1-x)/2):
            return True
        if z >= (y+y*y if j==1 else y/2):
            return False
    if R > 500000:
        raise ArithmeticError('端点界须增加精度')
    A,B = 3**R,3**v
    D,Z = (1 << S)-A,B-(1 << u)
    return Z>0 and A*Z < B*D and (j*Z)<<S < D<<(h+1)


def screen(S,R):
    """0 < δ ≤ 1/4 时按行列式和模逆枚举，允许非互质。"""
    x,y = S-R*HI, S-R*LO
    assert 0 < x <= y <= F(1,4)
    g = gcd(S,R)
    s,r = S//g,R//g
    inv = pow(s,-1,r)
    ans = {1:[],2:[]}
    nmax = 1 if R*y <= 1 else int(R*(2*y+y*y))
    for n in range(g,nmax+1,g):
        for v in range((n//g)*inv%r,R,r):
            if v==0:
                continue
            u = (S*v-n)//R
            assert S*v-R*u==n
            for j in (1,2):
                if test(S,R,u,v,j):
                    ans[j].append((u-j+1,v))
    return {j:sorted(items,key=lambda hv:hv[1]) for j,items in ans.items()}

def check_relaxation(S,R,u,v,j):
    """只保证余数递推可实现。检查它是否也是这个串的真实余数。"""
    h = u-(j-1)
    assert test(S,R,u,v,j)
    word = (0,)*(1+h-v)+(1,)*v+(0,)*(S-1-h-(R-v))+(1,)*(R-v)
    assert len(word)==S and sum(word)==R
    D = (1 << S)-3**R
    r0 = 3**(R-v)*(3**v-(1 << u))
    r = r0
    for t,bit in enumerate(word):
        assert 0 < r < D
        k = -1 if t==0 else j if t==h else 0
        r, parity = divmod(3**bit*r-k*D,2)
        assert parity==0
    assert r==r0
    return orbit(word)[0][0]==r0


def check():
    count = noncop = 0
    for R in range(1,2001):
        S = (3**R).bit_length()
        assert not (S-R*HI <= F(1,4) < S-R*LO)
        if S-R*LO > F(1,4):
            continue
        assert screen(S,R)==pairs(S,R), (S,R)
        count += 1
        noncop += gcd(S,R)>1
    print("small slopes", count,"including noncoprime",noncop)
    # 独立检查 m=2 构造产生的形式余数轨道。
    examples = 0
    for a,b,p,q in farey(1000):
        S,R = 2*p-a,2*q-b
        if q>b and S-R*LO <= F(1,4):
            assert S*b-R*a == 2 and gcd(S,R)==1
            print('relaxation', S,R,a,b, 'actual?',check_relaxation(S,R,a,b,1))
            examples += 1
    assert examples


def scan(limit):
    records = set()
    strong = []
    survivors = []
    for a,b,p,q in farey(limit):
        if (p,q) in records:
            continue
        x,y = p-q*HI,p-q*LO
        assert not (x <= F(1,4) < y)
        if y > F(1,4):
            continue
        records.add((p,q))
        assert q*x>1 or q*y<=1
        if q*y <= 1:
            strong.append((p,q))
            options = screen(p,q)
            for j in (1,2):
                for h,v in options[j]:
                    u = h+j-1
                    assert (u,v)==(a,b) and p*v-q*u==1
                    survivors.append((p,q,u,v,j))
            print(p,q,'%.9g'%float(q*y), options)
    print('upper, strong, slopes, pairs',len(records),len(strong),
          len(set(x[:2] for x in survivors)),len(survivors))
    # 只对这两组小参数做完整的奇偶串复核。
    for S,R,u,v,j in survivors:
        if (S,R) in [(5,3),(27,17)]:
            for b0 in (0,1):
                assert list(matches(S,R,j,u-j+1,v,b0))==[]
    return survivors


if __name__ == '__main__':
    check()
    scan(10**22)
