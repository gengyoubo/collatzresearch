from fractions import Fraction as F
from itertools import product

def params(u):
 a,b=F(1),F(0)
 for w in u:
  b+=a*w/3
  a*=F(2,3**w)
 return a,b

def rows(m,v):
 words=[u for u in product((0,1),repeat=m) if sum(u)==v]
 for triple in product(words,repeat=3):
  if any(len({sum(u[:i]) for u in triple})==1 for i in range(1,m)):continue
  A=[];B=[]
  for i in range(m+1):
   (a,x),(b,y),(c,z)=[params(u[:i]) for u in triple]
   A.append((a+b+c)/3);B.append(x-2*y+z)
  yield triple,A,B


def verify_blocks():
 for m in range(1,4):
  for v in range(m+1):
   cases=list(rows(m,v))
   if not cases:continue
   if m==3 and v==1:
    assert all((1,0,0) in u and (0,0,1) in u for u,_,_ in cases)
    print(m,v,len(cases),"excluded by width")
    continue
   for sign in (1,-1):
    ratios=[]
    for u,A,B in cases:
     delta=B[-1]*3**v
     assert delta.denominator==1 and abs(delta)<2**m+3**v
     assert delta or len(set(u))==1
     if abs(delta)>=3**v:
      assert delta%3 and v>0
     k=max(2 if u[0][0]==u[2][0] else 1,A[-1]-sign*B[-1])
     assert min(k+sign*b for b in B)>0
     ratios.append((m*k+sign*sum(B[:-1]))/sum(A[:-1]))
    assert min(ratios)>=F(15,23)
    print(m,v,len(cases),sign,min(ratios))


def log_bounds(x):
 # log x = 2 atanh((x-1)/(x+1)), positive series with geometric tail
 z=F(x-1,x+1)
 n=60
 lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
 return lo,lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def verify_class():
 a,b=114208327604,72057431991
 p,q=10439860591,6586818670
 S,R=3*a,3*b
 assert a*q-b*p==-1 and 3*b<2*a and a<2*b
 l2,u2=log_bounds(2)
 l3,u3=log_bounds(3)
 L,H=S*l2-R*u3,S*u2-R*l3
 lo,hi=q*l3-p*u2,q*u3-p*l2
 assert 0<L<H and lo<hi<0 and hi+H < -lo
 # exp(z) <= 1/(1-z) for 0<=z<1
 assert H<1 and -lo<1
 upper=S*(-lo/(1+lo))**2/(4*L)
 lower=F(15,23)*(1-H)*(1+lo)
 assert upper<F(54,100)<F(65,100)<lower
 print('width threshold, Lambda, log rho, upper, lower (rounded)')
 print(*map(float,[1+F(b-2,a),L,lo,upper,lower]))


if __name__=='__main__':
 verify_blocks()
 verify_class()

