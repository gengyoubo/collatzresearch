from math import log
# Dickman rho via step integration rho'(u)=-rho(u-1)/u
h=1e-4;N=int(12/h);r=[1.0]*(N+1)
for i in range(int(1/h)+1,N+1):
    u=i*h; r[i]=r[i-1]-h*r[i-int(1/h)]/u
for y in (41,97,1000,10**4):
    u=(71*log(2)+log(3))/log(y)
    print(y,"u=%.2f"%u,"rho~%.2e"%r[int(u/h)] if u<12 else "u>12")
for K in (10**6,10**11,10**20):
    print("K",K,"rank needed r>=",log(K,2)/8-1)
print("3*2^71=",3*2**71, " largest 100-smooth pair 9591468737351909375")
