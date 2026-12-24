from mpmath import mp, log, floor, mpf
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def pv(x,n):
    v=[]
    for _ in range(n): v.append(x%2); x=T(x)
    return tuple(v)
# (c) Terras bijection and de Bruijn isomorphism
for k in range(0,13):
    vk={r:pv(r,k) for r in range(2**k)}
    assert len(set(vk.values()))==2**k
    for r in range(2**(k+1)):
        w=pv(r,k+1)
        assert pv(r%2**k,k)==w[:k] if k else True
        assert pv(T(r)%2**k,k)==w[1:], (k,r)
        for m in range(1,4):   # well-definedness on lifts
            assert pv(r+2**(k+1)*m,k+1)==w and (T(r+2**(k+1)*m)-T(r))%2**k==0
print('graph isomorphism Gamma_k ~ B(2,k): verified k=0..12')
# (b) continued fraction of alpha=log(3/2)/log 2 and gap bound
mp.dps=60; a=log(mpf(3)/2)/log(2); x=a; cf=[]
for _ in range(14):
    q=int(floor(x)); cf.append(q); x=1/(x-q)
p0,q0,p1,q1=0,1,1,0; qs=[]
for c in cf:
    p0,p1=p1,c*p1+p0; q0,q1=q1,c*q1+q0; qs.append(q1)
print('alpha =',mp.nstr(a,20),' CF =',cf)
print('denominators q_n =',qs)
# empirical: max circular gap of {j*alpha}, j=1..M, vs bound 2/q_n at M=q_n+q_{n-1}
import math
af=float(a)
for i in range(2,9):
    M=qs[i]+qs[i-1]; pts=sorted((j*af)%1 for j in range(1,M+1))
    gap=max([pts[i2+1]-pts[i2] for i2 in range(len(pts)-1)]+[1-pts[-1]+pts[0]])
    print(f'M=q_{i}+q_{i-1}={M}: max gap {gap:.3e}  <= 2/q_{i}={2/qs[i]:.3e}: {gap<=2/qs[i]}')
