# Small obstruction cycles: -1, -5, -17 (3x+1 on negatives), 3x+5 cycles (D=5).
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ms import *
def collatzT(x): return x//2 if x%2==0 else (3*x+1)//2
def T5(x): return x//2 if x%2==0 else (3*x+5)//2
cases=[]
for x0 in (-1,-5,-17):
    w,orb=word_from_ints(x0,collatzT); cases.append(('3x+1 cyc %d'%x0,w,orb))
for x0 in (23,19,5,1):
    w,orb=word_from_ints(x0,T5); cases.append(('3x+5 cyc %d'%x0,w,orb))
for name,w,orb in cases:
    c=Cyc(w); S=c.S
    print('==',name,'word',''.join(map(str,w)),'S',S,'R',c.R,'D',c.D,'x0',c.x[0],'orbit',orb[:6])
    if S<2:
        print('  S=1: no windows'); continue
    beta=c.R/S
    for p in range(1,S):
        for q in sorted(set([math.floor(p*beta),math.ceil(p*beta)])):
            Fs=[F(Z2(c,p,q,t)) for t in range(S)]
            cap=[t for t in range(S) if 0<Fs[t]<abs(c.D)]
            zer=[t for t in range(S) if Fs[t]==0]
            gs=[g(c,p,q,t) for t in range(S)]
            sg=sum(gs); sc=sum(Cen(c,p,q,t) for t in range(S))
            signs=''.join('+' if v>0 else ('-' if v<0 else '0') for v in gs)
            # sign of centered values
            cs=''.join('+' if v>0 else ('-' if v<0 else '0') for v in (Cen(c,p,q,t) for t in range(S)))
            print('  p=%d q=%d sumg=%+.4f sumCen=%+.4f g-signs %s cen-signs %s captured@%s zeros@%s'%(p,q,float(sg),float(sc),signs,cs,cap,zer))
