from fractions import Fraction as F
def T(x): return x/2 if x.numerator%2==0 else (3*x+1)/2
for x0,ws in [(11,[(3,2),(5,3)]),(-61,[(3,2),(5,3)]),(14,[(3,2),(5,3)])]:
    xs=[F(x0)]
    for i in range(12): xs.append(T(xs[-1]))
    print(x0,[int(v) for v in xs])
    for p,qq in ws:
        par=[v.numerator%2 for v in xs]
        N0=sum(par[:p]);N1=sum(par[p:2*p])
        z=xs[0]-2*F(3)**(qq-N0)*xs[p]+F(3)**(2*qq-N0-N1)*xs[2*p]
        print(' p,q',p,qq,'N0,N1',N0,N1,'z',z, 'P^2',(2**p-3**qq)**2)
