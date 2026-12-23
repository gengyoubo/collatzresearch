"""Aggregate enum_rows.csv. Run: python -I -B analyse_enum.py"""
import os, csv, math
import numpy as np
from collections import defaultdict
P = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'enum_rows.csv')
rows = list(csv.DictReader(open(P)))
num = ['S','K','Q','integer','Lam','W','E','err','dev','HH','J','emax','V','Ve','normb','maxb','Rmax','Nexc',
       'margin','recov_fail','def_at_cc','def_at_odd','ncc','Bmax','Jbound','cDelta','cSq','cCos','cW','cVarh',
       'cIncCC','cIncAll','cR','mp']
for r in rows:
    for k in num: r[k] = float(r[k])
N = len(rows)
print('words', N)
z = [r for r in rows if r['HH'] == 0]
print('HH=0 words:', [(r['w'], r['V'], r['normb']) for r in z])
print('integer words:', [r['w'] for r in rows if r['integer']])
print('min rounding margin', min(r['margin'] for r in rows))
hE = [r for r in rows if r['E'] < 0.484]; hErr = [r for r in rows if r['err'] < 0.484]
hW = [r for r in rows if r['W'] <= 2]; hBoth = [r for r in rows if r['E'] < 0.484 and r['W'] <= 2]
print('E<0.484: %d, err<0.484: %d, W<=2: %d, E<0.484&W<=2: %d, dev<3.484: %d' % (
    len(hE), len(hErr), len(hW), len(hBoth), sum(1 for r in rows if r['dev'] < 3.484)))
print('E<0.484&W<=2 words with S>=12:', [r['w'] for r in hBoth if r['S'] >= 12][:20])
# separation (phase_gluing): Delta<=E iff integer ; noninteger Delta>=1.2-E
viol = [r['w'] for r in rows if r['E'] < 0.6 and not r['integer'] and r['cDelta'] < 1.2 - r['E'] - 1e-9]
print('phase_gluing separation violations (E<0.6):', viol[:5], len(viol))
# J vs Jbound, Nexc <= J
print('J >= Jbound always:', all(r['J'] >= r['Jbound'] for r in rows if r['HH'] > 0),
      ' Nexc<=J always:', all(r['Nexc'] <= r['J'] for r in rows))
print('emax distribution', {k: sum(1 for r in rows if r['emax'] == k) for k in range(0, 8)})
print('recovery e=round(-H dp/3) fails in %d words (of %d); in E<0.484&W<=2: %d' % (
    sum(1 for r in rows if r['recov_fail'] > 0), N, sum(1 for r in hBoth if r['recov_fail'] > 0)))
print('maxb: min %.3g median %.3g max %.3g ; min 3/H_max = %.3g' % (
    min(r['maxb'] for r in rows), np.median([r['maxb'] for r in rows]), max(r['maxb'] for r in rows), 3/9))
# defect positions vs class changes
D = sum(r['J'] for r in rows); Dcc = sum(r['def_at_cc'] for r in rows); Dodd = sum(r['def_at_odd'] for r in rows)
E_cc = sum(r['ncc'] for r in rows) / sum(r['S'] for r in rows)
E_odd = sum(r['K'] for r in rows) / sum(r['S'] for r in rows)
print('defect edges %d: at class-change edge %.4f (baseline %.4f); at odd step %.4f (baseline %.4f)' % (
    D, Dcc/D, E_cc, Dodd/D, E_odd))
for name, sub in (('all', rows), ('W<=2', hW), ('E<0.484&W<=2', hBoth)):
    d = sum(r['J'] for r in sub)
    if d: print('  %-14s defects %6d  frac at class change %.4f  baseline %.4f' % (
        name, d, sum(r['def_at_cc'] for r in sub)/d, sum(r['ncc'] for r in sub)/sum(r['S'] for r in sub)))
print('Nexc/J mean (HH>0): %.3f ; Rmax/maxb median %.2f' % (
    np.mean([r['Nexc']/r['J'] for r in rows if r['J']]), np.median([r['Rmax']/r['maxb'] for r in rows if r['J']])))

print('\nper S (W<=2 subset): n, min HH>0, median HH, mean HH/S, min V(HH>0), median V, min normb, max normb, mean J, mean HH/log2Q')
for S in range(2, 21):
    sub = [r for r in hW if r['S'] == S and r['HH'] > 0]
    if not sub: continue
    print('%2d %6d %3d %5.1f %.3f %.3e %.3e %.2e %.2e %.2f %.3f' % (
        S, len(sub), min(r['HH'] for r in sub), np.median([r['HH'] for r in sub]),
        np.mean([r['HH'] for r in sub])/S, min(r['V'] for r in sub), np.median([r['V'] for r in sub]),
        min(r['normb'] for r in sub), max(r['normb'] for r in sub), np.mean([r['J'] for r in sub]),
        np.mean([r['HH']/math.log2(r['Q']) for r in sub])))
print('\nper S (all): n, frac HH=2, min HH, median HH, median J/S, median log2 Q / S')
for S in range(2, 21):
    sub = [r for r in rows if r['S'] == S and r['HH'] > 0]
    if not sub: continue
    print('%2d %6d %.3f %3d %5.1f %.3f %.3f' % (S, len(sub), np.mean([r['HH'] == 2 for r in sub]),
        min(r['HH'] for r in sub), np.median([r['HH'] for r in sub]), np.median([r['J']/S for r in sub]),
        np.median([math.log2(r['Q'])/S for r in sub])))

def spearman(a, b):
    ra = np.argsort(np.argsort(a)); rb = np.argsort(np.argsort(b))
    return float(np.corrcoef(ra, rb)[0, 1])
sub = [r for r in rows if r['HH'] > 0]
X = {k: np.array([r[k] for r in sub]) for k in num}
X['log2Q'] = np.log2(X['Q'])
print('\nSpearman correlations over HH>0 words (n=%d):' % len(sub))
for c in ['HH', 'J', 'log2Q', 'S', 'cDelta', 'cSq', 'cCos', 'cW', 'cVarh', 'cIncCC', 'cIncAll', 'cR', 'normb']:
    print('  %-8s  vs V %+.3f   vs HH %+.3f   vs V/S %+.3f' % (c, spearman(X[c], X['V']), spearman(X[c], X['HH']),
                                                         spearman(X[c], X['V']/X['S'])))
sub2 = [r for r in hBoth if r['HH'] > 0]
if len(sub2) > 10:
    X2 = {k: np.array([r[k] for r in sub2]) for k in num}
    print('Spearman over E<0.484 & W<=2, HH>0 (n=%d):' % len(sub2))
    for c in ['HH', 'cDelta', 'cSq', 'cCos', 'cW', 'cVarh', 'cIncCC', 'cIncAll', 'cR']:
        print('  %-8s  vs V %+.3f' % (c, spearman(X2[c], X2['V'])))
# HH vs log Q, S: least squares HH ~ a S + b log2 Q
A = np.vstack([X['S'], X['log2Q'], np.ones(len(sub))]).T
coef, res, *_ = np.linalg.lstsq(A, X['HH'], rcond=None)
print('\nHH ~ %.3f S + %.3f log2Q + %.3f' % tuple(coef))
for k in ('S', 'log2Q'):
    print('  corr(HH,%s) pearson %.3f' % (k, float(np.corrcoef(X[k], X['HH'])[0, 1])))
# ratio HH/Jbound
print('HH/Jbound median %.2f, min %.2f; fraction J==Jbound %.3f' % (
    np.median(X['HH']/np.maximum(X['Jbound'], 1)), min(X['HH']/np.maximum(X['Jbound'], 1)),
    np.mean(X['J'] == X['Jbound'])))
# counterexample hunts for candidates
z = [r for r in rows if r['HH'] == 0]
print('\ncandidate values on the HH=0 word(s):', [(r['w'], {c: round(r[c], 4) for c in ['cDelta','cSq','cCos','cW','cVarh','cIncCC','cIncAll','cR']}) for r in z])
print('min candidate over HH>0 words vs value at HH=0 word:')
for c in ['cDelta', 'cSq', 'cIncCC', 'cIncAll', 'cR', 'cVarh', 'cW']:
    v0 = z[0][c] if z else None
    below = sum(1 for r in sub if r[c] <= v0)
    print('  %-8s HH=0 value %.4g ; HH>0 min %.4g ; # HH>0 words with value <= HH0 value: %d' % (
        c, v0, min(r[c] for r in sub), below))
for c in ['cDelta', 'cSq', 'cIncCC', 'cIncAll']:
    q10 = np.quantile(X[c], 0.1); q90V = np.quantile(X['V'], 0.9)
    bad = [r for r in sub if r[c] <= q10 and r['V'] >= q90V]
    print('  %-8s tiny(<=10%%) but V top10%%: %d words, e.g. %s' % (c, len(bad), [(r['w'], round(r[c], 3), round(r['V'], 2)) for r in bad[:3]]))
# smallest V, normb
srt = sorted(sub, key=lambda r: r['V'])[:5]
print('\nsmallest V among HH>0:', [(r['w'], r['HH'], '%.4g' % r['V'], '%.3g' % r['normb'], int(r['Q'])) for r in srt])
srt = sorted(sub, key=lambda r: r['V']/r['normb'])[:5]
print('smallest V/normb among HH>0:', [(r['w'], r['HH'], '%.4g' % (r['V']/r['normb'])) for r in srt])
print('V/normb median %.1f' % np.median(X['V']/X['normb']))
print('fraction HH>0 with sqrt(V) > sqrt(Ve) - sqrt(normb) [triangle]:', np.mean(np.sqrt(X['V']) >= np.sqrt(X['Ve']) - np.sqrt(X['normb']) - 1e-12))
