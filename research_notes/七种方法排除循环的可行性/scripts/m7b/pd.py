import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from val import factor
from math import comb, log2
for S in range(5,90):
    K=int(S/log2(3))
    D=(1<<S)-3**K
    f=factor(D); P=max(f)
    print(S,K,D.bit_length(), 'log2P=%.1f'%log2(P), 'log2#words=%.1f'%log2(comb(S-1,K-1)), dict(f) if D.bit_length()<60 else len(f))
