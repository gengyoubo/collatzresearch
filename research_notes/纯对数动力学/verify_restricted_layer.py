"""Restricted Boolean layers for G2.2'. Standard library, exact integers."""
from itertools import product
from math import comb
from verify_phase_bands import affine, bits, height_ok, EXAMPLES
from verify_rounding_lattice import WORD_E


def ceildiv(x, y):
    return -(-x//y)


def degree(L, U, q=0):
    # q=0 means exact integer coefficients.
    r = U[-1]
    best = 0
    for i in range(1, len(U)-1):
        if q == 0:
            best = max(best, U[i]-L[i])
            continue
        for j in range(U[i]-L[i], best, -1):
            if (2**(i+j-2)*3**(r-U[i])) % q:
                best = j
                break
    return best


def paths(lo,hi):
    return ''.join(str(y-x) for x,y in zip(lo,lo[1:])), ''.join(str(y-x) for x,y in zip(hi,hi[1:]))


def compact(A):
    B=[set(s) for s in A]
    for i in range(1,len(B)):
        B[i] &= B[i-1] | {a+1 for a in B[i-1]}
    for i in range(len(B)-2,-1,-1):
        B[i] &= B[i+1] | {a-1 for a in B[i+1]}
    return B if B[0] else None


def count(A):
    c={0:1}
    for J in A[1:]:
        c={a:c.get(a,0)+c.get(a-1,0) for a in J}
    return sum(c.values())


def envelope(A):
    return list(map(min,A)),list(map(max,A))


def summary(A):
    if not A:
        return None
    L,U=envelope(A)
    holes=sum(u-l+1-len(a) for l,u,a in zip(L,U,A))
    return (count(A),degree(L,U),holes)


class Layer:
    def __init__(self,S,R,n,u,s):
        self.S,self.R,self.n,self.u,self.s = S,R,n,u,s
        self.f,self.b=len(u),s.count('1')
        self.ell=S-len(u)-len(s)
        self.r=R-u.count('1')-self.b
        self.a0=u.count('1')
        assert 0<=self.r<=self.ell and u==bits(n,len(u))
        a,c=affine(u)
        self.y,e=divmod(a*n+c,2**len(u))
        assert not e
        a,c=affine(s)
        self.z,e=divmod(2**len(s)*n-c,a)
        assert not e and self.z>0
        P,Q=3**R,2**S
        assert P<Q
        self.T=(1<<self.ell)*self.z-3**self.r*self.y
        def cost(w,i,j):
            total=0
            for d in w:
                if d=='1':
                    total += self.weight(i,j)
                    j+=1
                i+=1
            return total
        fixed=cost(u,0,0)+cost(s,S-len(s),R-self.b)
        self.vlo=3*(Q-P)*n-fixed
        self.vhi=6*(Q-P)*n*Q//P-fixed

    def weight(self,i,j):
        return 1 << (self.S+i-j*self.S//self.R)

    def anchor(self):
        S,R=self.S,self.R
        if any(S*self.u[:i].count('1')<R*i for i in range(self.f+1)):
            return None
        if any(S*(self.b-self.s[:i].count('1'))>R*(len(self.s)-i)
               for i in range(len(self.s)+1)):
            return None
        return compact([set(range(max(0, self.r+i-self.ell,ceildiv((i+self.f)*R,S)-self.a0),
                                  min(self.r,i)+1)) for i in range(self.ell+1)])

    def bounds(self,A,mode):
        # Each entry is the min and max over all paths reaching a vertex.
        dyadic = mode=='dyadic'
        front=[{0:(0,0)}]
        for i in range(self.ell):
            nxt={}
            for j in A[i+1]:
                vals=[]
                if j in front[-1]:
                    vals.extend(front[-1][j])
                if j-1 in front[-1]:
                    vals.extend(x+self.weight(i+self.f,j-1+self.a0) if dyadic else 3*x+2**i
                                for x in front[-1][j-1])
                nxt[j]=(min(vals),max(vals))
            front.append(nxt)
        back=[None]*self.ell+[{self.r:(0,0)}]
        for i in range(self.ell-1,-1,-1):
            row={}
            for j in A[i]:
                vals=[]
                if j in back[i+1]:
                    vals.extend(x if dyadic else 2*x for x in back[i+1][j])
                if j+1 in back[i+1]:
                    vals.extend(x+self.weight(i+self.f,j+self.a0) if dyadic else 2*x+3**(self.r-j-1)
                                for x in back[i+1][j+1])
                row[j]=(min(vals),max(vals))
            back[i]=row
        return front,back

    def prune(self,A,mode):
        if A is None:
            return None, []
        assert mode in ('dyadic','real','integer','unit')
        if mode=='unit':
            assert self.y % 3
        front,back=self.bounds(A,mode)
        B=[]
        for i,row in enumerate(A):
            keep=set()
            for j in row:
                l,u=front[i][j]
                p,q=back[i][j]
                if mode=='dyadic':
                    ok=(l+p<=self.vhi and u+q>=self.vlo)
                else:
                    lo=3**j*self.y+l
                    hi=3**j*self.y+u
                    m=(1<<(self.ell-i))*self.z
                    P=3**(self.r-j)
                    Q=2**i
                    if mode=='real':
                        ok=(P*lo<=Q*(m-p) and P*hi>=Q*(m-q))
                    else:
                        bot=max(ceildiv(lo,Q),ceildiv(m-q,P),1)
                        top=min(hi//Q,(m-p)//P)
                        ok=bot<=top and (mode=='integer' or bot<top or bot%3!=0)
                if ok:
                    keep.add(j)
            B.append(keep)
        return compact(B), [i for i,row in enumerate(B) if not row]

    def iterate(self,A,mode):
        steps=0
        while A:
            B,empty=self.prune(A,mode)
            steps+=1
            if B==A or not B:
                return B,steps,empty
            A=B
        return None,0,[]


def layer(w,n,h):
    R=w.count('1')
    u=w[:(R*R-1).bit_length()]
    s=w[[i for i,c in enumerate(w) if c=='1'][-h]:] if h else ''
    return Layer(len(w),R,n,u,s)


def cube(L,U,i,l,u,h):
    # Choose a common background between the two pinned paths.
    A=[max(x,u-max(0,i-j)) for j,x in enumerate(L)]
    B=[min(v,l+max(0,j-i)) for j,v in enumerate(U)]
    bot=[min(b,a+h) for a,b in zip(A,B)]
    top=[max(x,a) for x,a in zip(bot,A)]
    assert bot[i]==l and top[i]==u and all(x<=y<=z for x,y,z in zip(L,bot,U))
    assert all(x<=y<=z for x,y,z in zip(bot,top,U))
    p,q=paths(bot,top)
    assert set(p+q)<=set("01")
    assert p[i-1:i+1]=='01' and q[i-1:i+1]=='10'
    assert all(c<=d for c,d in zip(p[:i],q[:i])) and all(c>=d for c,d in zip(p[i:],q[i:]))
    return p,q


def certificates(o,A,q=0):
    L,U=envelope(A)
    d=degree(L,U,q)
    assert all(len(row)==max(row)-min(row)+1 for row in A)
    if not d:
        return (0,0,0)
    for i in range(1,o.ell):
        if U[i]-L[i]<d or (q and 2**(i+d-2)*3**(o.r-U[i])%q==0):
            continue
        for h in range(o.r+1):
            pair=cube(L,U,i,U[i]-d,U[i],h)
            if all(height_ok(o.u+v+o.s,o.n) for v in pair):
                return d,i,h
    raise AssertionError(("upper bound only",o.S,o.n,q,d))
