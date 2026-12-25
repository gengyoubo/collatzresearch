import itertools, math
from sympy import Matrix, symbols, Poly, factor_list, ZZ, gcd, prod, expand
lam=symbols('lam')

def Mw(wv):
    """rows: 2 x_{i+1} - 3^{w_i} x_i = w_i D ; cyclic.  M = 2P - diag(3^{w_i})"""
    S=len(wv)
    M=[[0]*S for _ in range(S)]
    for i in range(S):
        M[i][i]-=3**wv[i]
        M[i][(i+1)%S]+=2
    return Matrix(M)

def cval(wv):
    S=len(wv); return sum(3**sum(wv[i+1:])*2**i for i in range(S) if wv[i])

print("="*76)
print("(1) IS THE FAMILY {M_w} ISOSPECTRAL?   M_w = 2P - diag(3^{w_i})")
print("="*76)
for S,R in [(5,3),(6,4),(7,3),(8,5)]:
    D=2**S-3**R
    chis=set(); dets=set()
    for js in itertools.combinations(range(S),R):
        wv=[0]*S
        for j in js: wv[j]=1
        M=Mw(wv); chis.add(Poly(M.charpoly(lam).as_expr(),lam)); dets.add(M.det())
    pred=expand((lam+1)**(S-R)*(lam+3)**R - 2**S)
    pred=Poly(((-1)**S)*pred,lam)
    print(f"  S={S} R={R}: #distinct charpolys over all {math.comb(S,R)} words = {len(chis)}, #distinct dets = {len(dets)} {dets}")
    print(f"             det = +-D ? D={D}; matches (-1)^S[(x+1)^(S-R)(x+3)^R - 2^S] ? {list(chis)[0]==pred}")

print()
print("="*76)
print("(2) SMITH NORMAL FORM: can the single congruence D|c be SPLIT?")
print("="*76)
from sympy.matrices.normalforms import smith_normal_form
for S,R in [(5,3),(6,4),(7,4),(8,5),(9,5)]:
    D=2**S-3**R
    shapes={}
    for js in itertools.combinations(range(S),R):
        wv=[0]*S
        for j in js: wv[j]=1
        sn=smith_normal_form(Mw(wv))
        inv=tuple(abs(sn[i,i]) for i in range(S))
        shapes[inv]=shapes.get(inv,0)+1
    print(f"  S={S} R={R} D={D}: invariant factors seen = {list(shapes.keys())}  counts {list(shapes.values())}")
print("  -> if every word gives (1,...,1,|D|) the cokernel is CYCLIC Z/D and")
print("     the condition D|c(w) admits no CRT/SNF splitting whatsoever.")
