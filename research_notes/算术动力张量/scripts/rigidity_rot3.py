import itertools, math
from math import gcd
from sympy import Matrix, symbols, Poly, factor_list, expand, eye, zeros
lam=symbols('x')

def Mw(wv):
    S=len(wv); M=[[0]*S for _ in range(S)]
    for i in range(S):
        M[i][i]-=3**wv[i]; M[i][(i+1)%S]+=2
    return Matrix(M)
def cval(wv):
    S=len(wv); return sum(3**sum(wv[i+1:])*2**i for i in range(S) if wv[i])

print("="*76)
print("(5) THE QUADRATIC FACTORS that appear beyond gcd(S,R)")
print("="*76)
for S,R in [(11,4),(13,2),(13,8),(14,4),(15,6),(16,2),(17,4),(17,10),(18,6)]:
    f=factor_list(expand((lam+1)**(S-R)*(lam+3)**R - 2**S))
    qs=[p for p,e in f[1] if Poly(p,lam).degree()==2]
    print(f"  S={S:>3} R={R:>3} gcd={gcd(S,R)}:  quadratic factor(s) {qs}")

print()
print("="*76)
print("(6) IS THERE A w-DEPENDENT MODULE INVARIANT?")
print("    End_Z(Z^S as Z[M_w]-module) = centraliser of M_w in M_S(Z): an ORDER in K.")
print("    Compute its index over Z[M_w].  If that index varies with w it is a new,")
print("    manifestly non-rank-permutation-invariant statistic.")
print("="*76)
def centraliser_index(M,S):
    # kernel of X -> XM - MX  on Z^{S*S}
    rows=[]
    for a in range(S):
        for b in range(S):
            # coefficient of X[i][j] in (XM-MX)[a][b]
            r=[0]*(S*S)
            for j in range(S): r[a*S+j]+=M[j,b]
            for i in range(S): r[i*S+b]-=M[a,i]
            rows.append(r)
    K=Matrix(rows).nullspace()
    if len(K)!=S: return None
    # integral basis of the kernel lattice intersected with Z^{S*S}
    B=Matrix.hstack(*K)
    den=1
    for e in B: den=den*e.q//gcd(den,e.q)
    Bi=(B*den)
    from sympy.matrices.normalforms import hermite_normal_form
    L=hermite_normal_form(Bi.T.applyfunc(lambda z:int(z)).T)   # S*S x S
    # express I, M, ..., M^{S-1} in the basis L
    cols=[]; P=eye(S)
    for _ in range(S):
        cols.append([P[i,j] for i in range(S) for j in range(S)]); P=P*M
    Z=Matrix(cols).T
    sol=L.solve_least_squares(Z) if L.rows!=L.cols else L.solve(Z)
    return abs(sol.det())
for S,R in [(5,3),(6,4),(7,4),(8,5)]:
    D=2**S-3**R; seen={}
    for js in itertools.combinations(range(S),R):
        wv=[0]*S
        for j in js: wv[j]=1
        try: idx=centraliser_index(Mw(wv),S)
        except Exception as e: idx=f"err"
        seen.setdefault(str(idx),[]).append((''.join(map(str,wv)),cval(wv)%abs(D)))
    print(f"  S={S} R={R} D={D}:")
    for k,v in seen.items():
        print(f"     index={k:>8}  {len(v):>4} words, e.g. {v[0][0]} (c mod D = {v[0][1]})")
