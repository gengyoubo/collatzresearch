import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core import numerators
from math import log, gcd
from fractions import Fraction as F
import decimal
def christoffel(S,K):  # lower mechanical word: w_t = floor((t+1)K/S)-floor(tK/S)
    return [((t+1)*K)//S-(t*K)//S for t in range(S)]
for S,K in [(8,5),(65,41),(485,306),(24727,15601)]:
    D=2**S-3**K
    if D<=0: print(S,K,'D<0'); continue
    w=christoffel(S,K); c,D,_=numerators(w,3)
    cmin=min(c); g=gcd(D,c[0])
    # log2 of xmin
    l2=cmin.bit_length()-D.bit_length()
    Lam=S*log(2)-K*log(3) if S<2000 else None
    print('S=%d K=%d log2(D)=%d log2(xmin)~%d gcd=%d'%(S,K,D.bit_length(),l2,g), 'Lam=%s'%Lam)
