"""List obstruction-family cycles used as test objects. python -I -B fam_list.py"""
from cl_core import find_cycles
FAMS = [(3, 1, 'neg 3x+1 (D<0)'), (3, 5, '3x+5'), (3, 7, '3x+7'), (3, 13, '3x+13'), (5, 1, '5x+1')]
def family_objects():
    objs = []
    for m, d, name in FAMS:
        for w, mn, S in find_cycles(m, d, 3000 if m == 3 else 300):
            D = 2**len(w) - m**sum(w)
            if m == 3 and d == 1 and D > 0: continue   # the positive 3x+1 cycle {1,2} is in the main list
            objs.append((name, m, d, w, mn))
    return objs
if __name__ == '__main__':
    for name, m, d, w, mn in family_objects():
        S = len(w); K = sum(w)
        print(name, ''.join(map(str, w)), 'S=%d K=%d D=%d min=%d' % (S, K, 2**S - m**K, mn))
