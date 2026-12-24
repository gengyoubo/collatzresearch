# verify C(sigma w) = (a C(w) + D)/2^{u_1}  exactly, for random words, several a
import random
def C_of(a, us):
    K=len(us); s=0; C=0
    for i in range(K):
        C+=a**(K-1-i)*2**s; s+=us[i]
    return C
bad=0; n=0
for _ in range(20000):
    K=random.randint(1,12); us=[random.randint(1,5) for _ in range(K)]; S=sum(us)
    for a in (3,5,7,181):
        D=2**S-a**K; C=C_of(a,us); C1=C_of(a,us[1:]+us[:1])
        n+=1
        if C1*2**us[0]!=a*C+D: bad+=1
print("tests",n,"failures",bad)
