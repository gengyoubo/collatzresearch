from decimal import Decimal as Dc, getcontext
from math import gcd
getcontext().prec=80
a,b=114208327604,72057431991; p,qp=10439860591,6586818670
S,R=3*a,3*b
print("aq'-bp=",a*qp-b*p, " gcd(p,S)=",gcd(p,S), "det Sq'-pR=",S*qp-p*R)
L2,L3=Dc(2).ln(),Dc(3).ln()
La=a*L2-b*L3; Lam=3*La
d0=qp*L3-p*L2
print("Lambda_a=",La," Lambda=",Lam)
print("delta0=log rho=",d0, " (log3-p*La)/a=",(L3-p*La)/a)
mu=(d0.exp()-1)**2
X71=Dc(2)**71
print("mu=",mu," mu*2^71=",mu*X71," 1/mu /2^71=",1/mu/X71)
HMo=R/(3*Lam); print("R/(3Lam) log2=",HMo.ln()/L2)
HMa=S/(4*Lam); print("S/(4Lam) log2=",HMa.ln()/L2)
em=(qp+2)/(3*X71); print("eps_max<=",em," ratio",em/d0)
dmax=(d0+em).exp()-1; dmin=d0.exp()-1
print("ThmC const dmax^2*S/(4Lam)=",dmax**2*HMa, " dmin^2*..=",dmin**2*HMa)
def g(k): return gcd(2**k-1,3**k-1)
print([g(k) for k in range(1,25)])
