import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from coupled_cycles import cycle_c
from trans import transitions
T = transitions(1)
for w, p, q in [((0,0,0,1,1,1,1,0,1,1,1), 5, 3), ((0,1,1), 1, 1), ((0,1,1), 2, 1)]:
    C, D = cycle_c(w); S = len(w); xs = [c//D for c in C]
    pref = [0]
    for b in w*20: pref.append(pref[-1]+b)
    print('word', ''.join(map(str, w)), 'p', p, 'q', q)
    for t in range(S+1):
        tt = t % S
        H = [pref[tt+i*p]-pref[tt] - i*q for i in range(3)]
        m = max(H); A = tuple(3**(m-h) for h in H)
        x3 = (xs[tt], xs[(tt+p) % S], xs[(tt+2*p) % S])
        I = A[0]*x3[0] - 2*A[1]*x3[1] + A[2]*x3[2]
        v = tuple(x & 1 for x in x3)
        e = [(d, b, J) for vv, d, b, J in T[A] if vv == v]
        if t < S: d, b, J = e[0]; print(f'  t={t} x={x3} A={A} I={I} v={"".join(map(str,v))} d={d} J={J} -> I\'={(3*I+J)//(2*d)}')
