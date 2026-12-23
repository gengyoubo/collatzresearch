# table.py -- separation table family x layer, glue invariants. usage: python -I table.py all.json
import sys, json
from collections import Counter, defaultdict
from fractions import Fraction as F
d = json.load(open(sys.argv[1]))
fams = defaultdict(list)
for r in d:
    f = r['fam']
    if f == 'iii_3x+q' and r.get('c_Phi1') and r.get('c_bw_div_P') and r['g'] >= 2: fams['iii_3x+P(Phi1-type)'].append(r)
    if f == 'iv_rational':
        f = f + ('_D>0' if int(r['D']) > 0 else '_D<0')
    if f == 'vi_BM':
        f = f + ('_D>0' if int(r['D']) > 0 else '_D<0')
    fams[f].append(r)

def seps(r):
    a = (not r['a_m3']) or r['a_trivword']
    b = (r['b_signD'] < 0) or (r['b_signx'] < 0)
    c = (int(r['bw']) > 1)
    return a, b, c

print("== sanity ==")
print("sign x == sign D for all:", all(r['b_signD'] == r['b_signx'] for r in d))
print("x_t 3-adic units for all m=3:", all(r['a_x3unit'] for r in d if r['m'] == 3))
print("product formula max |sum| :", max(r['pf_maxsum'] for r in d))
print("pf slack (log xmin + log b_w >= 0) min:", min(r['pf_slack'] for r in d))
print("own-q carries all zero for every realised object:", all(r.get('g_kapq_nonzero', 0) == 0 for r in d if r.get('d') is not None))
print("kappa(N=|D|) all zero  <=> b_w=1 :", all((r['g_kap_nonzero'] == 0) == (int(r['bw']) == 1) for r in d))
print("2-adic tail period 1 <=> b_w=1 (where computed):",
      all((r['a_2tail'][0] == 1) == (int(r['bw']) == 1) for r in d if r['a_2tail'][0] is not None),
      " tail 0^inf <=> b_w=1 & x>0:", all((r['a_2tail'][1] == '0^inf') == (int(r['bw']) == 1 and r['b_signx'] > 0) for r in d if r['a_2tail'][0] is not None))

print("\n== separation table: fraction of members separated by layer (scale-free) ==")
print("%-26s %5s | %-6s %-6s %-6s | none  only-a only-b only-c  >=2" % ("family", "N", "a", "b", "c"))
for f in sorted(fams):
    L = fams[f]; n = len(L); S = [seps(r) for r in L]
    ca = sum(s[0] for s in S); cb = sum(s[1] for s in S); cc = sum(s[2] for s in S)
    k = Counter(tuple(s) for s in S)
    none = k[(False, False, False)]
    oa = k[(True, False, False)]; ob = k[(False, True, False)]; oc = k[(False, False, True)]
    print("%-26s %5d | %-6s %-6s %-6s | %4d %6d %6d %6d %4d" % (f, n, "%d" % ca, "%d" % cb, "%d" % cc, none, oa, ob, oc, n-none-oa-ob-oc))

print("\n== b-layer scale-free window data (partner, non-proportional windows) ==")
print("%-26s  #obj  any(tl&alt)  any-zero  zero&tl&alt  xmin<1  muS/T<1(any win)  signchg dist(top)" % "family")
for f in sorted(fams):
    L = fams[f]
    tla = sum(1 for r in L if any(W['tl'] and W['alt'] for W in r['wins']))
    zz = sum(1 for r in L if any(W['zeros'] for W in r['wins']))
    ztla = sum(1 for r in L if any(W['zeros'] and W['tl'] and W['alt'] for W in r['wins']))
    xm = sum(1 for r in L if r['b_xmin'] < 1)
    mu = sum(1 for r in L if any(W['muS_T'] < 1 for W in r['wins']))
    sc = Counter(W['signchg'] for r in L for W in r['wins'])
    print("%-26s %5d %8d %10d %10d %8d %10d   %s" % (f, len(L), tla, zz, ztla, xm, mu, sc.most_common(5)))

print("\n== c-layer: b_w, zeros, min|I| ==")
for f in sorted(fams):
    L = fams[f]
    bws = Counter(int(r['bw']) == 1 for r in L)
    z = Counter(sum(W['zeros'] for W in r['wins']) > 0 for r in L)
    small = sum(1 for r in L if any(W['smallI'] for W in r['wins']))
    print("%-26s b_w=1:%d  b_w>1:%d | has zero:%d | 0<|I|<1 somewhere:%d" % (f, bws[True], bws[False], z[True], small))

print("\n== glue: carries kappa (N=|D|, target q=1) ==")
for f in sorted(fams):
    L = fams[f]
    allz = sum(1 for r in L if r['g_kap_nonzero'] == 0)
    frac = sum(r['g_kap_nonzero']/r['S'] for r in L)/len(L)
    ks = Counter(v for r in L for v in r['g_kap_set'])
    print("%-26s all-kappa-0: %d/%d  mean frac nonzero %.3f  kappa values(top) %s" % (f, allz, len(L), frac, ks.most_common(6)))

print("\n== glue: pair (c mod |D|, sign D) ==")
for f in sorted(fams):
    L = fams[f]
    k = Counter((r['c_cmodD'] == '0', r['b_signD']) for r in L)
    print("%-26s %s" % (f, dict(k)))

print("\n== glue: product formula means (Linf, L2, L3, LD, Lrest) and 2-adic tail ==")
for f in sorted(fams):
    L = fams[f]; n = len(L)
    mm = [sum(r['pf_mean'][i] for r in L)/n for i in range(5)]
    tails = Counter((r['a_2tail'][0] == 1 if r['a_2tail'][0] is not None else 'big', r['a_2tail'][1]) for r in L)
    sl = min(r['pf_slack'] for r in L)
    print("%-26s inf=%7.3f  2=%7.3f  3=%6.3f  D=%7.3f  rest=%7.3f  min slack=%.3f  tails=%s" % (f, *mm, sl, dict(tails)))

print("\n== a-layer residues of realised integer cycles (n-units) ==")
for f in sorted(fams):
    L = [r for r in fams[f] if 'a_mod9' in r]
    if not L: continue
    m9 = Counter(tuple(r['a_mod9']) for r in L); m8 = Counter(tuple(r['a_mod8']) for r in L)
    has0mod3 = sum(1 for r in L if any(v % 3 == 0 for v in r['a_mod9']))
    print("%-26s n=%d  any n_t=0 mod 3: %d   mod9 sets(top3) %s   mod8 sets(top3) %s" % (f, len(L), has0mod3, m9.most_common(3), m8.most_common(3)))

print("\n== listing of small named cycles ==")
for f in ('i_trivial', 'ii_neg3x+1', 'v_mx+1', 'iii_3x+P(Phi1-type)'):
    for r in fams[f][:12]:
        print("[%s] %s S=%d K=%d g=%d D=%s b_w=%s seps(a,b,c)=%s Mrev=%s Wbal=%.3f kap0=%d" % (f, r['label'], r['S'], r['K'], r['g'], r['D'], r['bw'], seps(r), r['b_Mrev'], r['b_Wbal'], r['g_kap_nonzero'] == 0))
        for W in r['wins'][:6]:
            print("     win(%d,%d) Dp=%s tl=%d alt=%d zeros=%d chg=%d muS/T=%.3f mu*xmin=%.3f signs=%s" % (W['p'], W['q'], W['Dp'], W['tl'], W['alt'], W['zeros'], W['signchg'], W['muS_T'], W['mu_xmin'], W['signs'][:40]))
