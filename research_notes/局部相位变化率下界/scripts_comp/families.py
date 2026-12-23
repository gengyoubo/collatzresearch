"""Task 3: obstruction families. For each (m,d,sign of D) enumerate Lyndon words S<=SMAX, compute the
phase energy with the analogous predictor (mod-2m local classes, 2^j r = d mod m), and compare
HH=0 with integrality of d*c/D. Run: python -I -B families.py [SMAX]"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase_core import phase, lyndon
from collections import Counter

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
FAM = [(3, 1, -1, '3x+1, D<0 (negative cycles = 3x-1 cycles)'),
       (5, 1, +1, '5x+1, D>0'), (5, 1, -1, '5x+1, D<0'),
       (3, 5, +1, '3x+5, D>0'), (3, 5, -1, '3x+5, D<0'),
       (3, 7, +1, '3x+7, D>0'), (3, 7, -1, '3x+7, D<0'),
       (3, 13, +1, '3x+13, D>0'), (3, 13, -1, '3x+13, D<0'),
       (3, 1, +1, '3x+1, D>0 (reference)')]

def fmt(o):
    return ('%s S=%d K=%d D=%d Lam=%+.4f W=%.3f E=%.4f err=%.4f HH=%d V=%.3e |b|^2=%.3e min x=%s'
            % (o['w'], o['S'], o['K'], o['D'], float(o['Lam']), float(o['W']), float(o['E']), float(o['err']),
               o['HH'], float(o['V']), float(o['normb']), min(o['xs'], key=abs)))

for (m, d, sg, name) in FAM:
    cnt = Counter(); ints = []; zero_nonint = []
    smax = SMAX if not (m == 3 and d == 1 and sg == 1) else min(SMAX, 16)
    for S in range(1, smax + 1):
        for w in lyndon(S):
            K = sum(w)
            if K == 0: continue
            D = 2**S - m**K
            if D == 0 or (D > 0) != (sg > 0): continue
            o = phase(w, m, d, profile=False)
            if o['HH'] == 0 or o['integer'] or o['margin'] < 1e-8:
                o = phase(w, m, d, backend='mp', dps=50, profile=False)
            cnt['words'] += 1
            cnt['HH=0'] += (o['HH'] == 0)
            cnt['integer'] += o['integer']
            if o['integer']: ints.append(o)
            if o['HH'] == 0 and not o['integer']: zero_nonint.append(o['w'])
            sep = m/5                               # separation threshold: E < (2m)/10
            if o['E'] < sep:
                cnt['E<2m/10'] += 1
                cnt['E<2m/10 & (HH=0)!=(int)'] += ((o['HH'] == 0) != o['integer'])
    print('== %s  (m=%d, d=%d, S<=%d)' % (name, m, d, smax), dict(cnt), 'HH=0 but non-integer:', zero_nonint)
    for o in ints:
        print('   integer cycle:', fmt(o), ' rounding recovers x:' , o['HH'] == 0)
