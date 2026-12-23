import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from coupled_cycles import cycle_c
for w in [(1,), (0,1,1), (0,0,0,1,1,1,1,0,1,1,1), (0,1)]:
    C, D = cycle_c(w); S = len(w); R = sum(w)
    xs = [c//D for c in C]
    print('word', ''.join(map(str, w)), 'D', D, 'x', xs)
    pref = [0]
    for b in w*20: pref.append(pref[-1]+b)
    for p in range(1, 3*S+1 if S > 1 else 4):
        for q in range(0, p+1):
            two = True; signs = ''
            for t in range(S):
                H = [pref[t+i*p]-pref[t] - i*q for i in range(3)]
                m = max(H); A = [3**(m-h) for h in H]
                I = A[0]*xs[t] - 2*A[1]*xs[(t+p) % S] + A[2]*xs[(t+2*p) % S]
                two &= (max(H)-min(H) <= 1)
                signs += '-' if I < 0 else ('0' if I == 0 else '+')
            if two or set(signs) == {'-'}:
                print(f'   p={p} q={q} two-layer-all={two} signs={signs}')
