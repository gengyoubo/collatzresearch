"""For each step of YAH's published proofs of T\\{rho} (proofs/collatz-T-NN.log), check whether the
interpretation also weakly orients bd->fd (and whether [gd] >= [fd]).  YAH composition is RTL:
[st](x) = [s]([t](x)).  Natural: (+,*), empty cell = 0.  Arctic: (max,+), empty cell = -inf."""
import re, sys, glob, os
NEG = float("-inf")
def parse_blocks(path):
    L = open(path, encoding="utf-8").read().splitlines()
    steps, i = [], 0
    while i < len(L):
        m = re.match(r"(Natural|Arctic): dimension (\d+)", L[i])
        if not m: i += 1; continue
        kind, d = m.group(1), int(m.group(2)); i += 1
        interp = {}
        while i < len(L) and not L[i].startswith("[") : i += 1
        while i < len(L) and re.match(r"\[(\w)\]:", L[i]):
            s = L[i][1]
            if d == 1:
                mm = re.match(r"\[(\w)\]: \[(.*?)\] x  \+  \[(.*?)\]", L[i]); i += 2
                zero = 0 if kind == "Natural" else NEG
                e1, e2 = mm.group(2).strip(), mm.group(3).strip()
                interp[s] = ([[int(e1) if e1 else zero]], [int(e2) if e2 else zero]); continue
            rows = L[i:i + d]; i += d + 1
            M, v = [], []
            for r in rows:
                body = r.split(":", 1)[1] if r.startswith("[") else r[r.index(r.strip()[0]):] if r.strip() else r
                parts = re.split(r"[/\\|]", r[r.find(":")+1:] if r.startswith("[") else r)
                parts = [p for p in parts]
                # parts: ['  ', matrix, ' x  + ', ' ', vector, '']
                segs = [p for idx, p in enumerate(parts) if idx in (1, 3)]
                mat, vec = segs[0], segs[1]
                l = (len(mat) + 1) // d - 1
                ent = [mat[j*(l+1): j*(l+1)+l].strip() for j in range(d)]
                zero = 0 if kind == "Natural" else NEG
                M.append([int(e) if e else zero for e in ent])
                v.append(int(vec.strip()) if vec.strip() else zero)
            interp[s] = (M, v)
        steps.append((kind, d, interp))
    return steps
def ops(kind):
    if kind == "Natural": return (lambda a, b: a + b), (lambda a, b: a * b), 0
    return max, (lambda a, b: a + b if a != NEG and b != NEG else NEG), NEG
def comp(kind, A, B):  # [A]([B](x))
    add, mul, z = ops(kind); (MA, vA), (MB, vB) = A, B; d = len(MA)
    M = [[z]*d for _ in range(d)]; v = list(vA)
    for i in range(d):
        for j in range(d):
            acc = z
            for k in range(d): acc = add(acc, mul(MA[i][k], MB[k][j]))
            M[i][j] = acc
        acc = z
        for k in range(d): acc = add(acc, mul(MA[i][k], vB[k]))
        v[i] = add(acc, vA[i])
    return M, v
def geq(A, B):
    return all(a >= b for ra, rb in zip(A[0], B[0]) for a, b in zip(ra, rb)) and all(a >= b for a, b in zip(A[1], B[1]))
root = r"C:/Users/gengy/AppData/Local/Temp/claude/s/648587965014/scratchpad/yah/repo/proofs"
names = ["ad","bd","ae","af","ag","be","bf","bg","ce","cf","cg"]
for k in range(1, 12):
    path = os.path.join(root, f"collatz-T-{k:02d}.log")
    txt = open(path, encoding="utf-8").read()
    steps = parse_blocks(path)
    res = []
    for kind, d, I in steps:
        if "b" not in I or "d" not in I or "f" not in I: res.append("-"); continue
        bd, fd, gd = comp(kind, I["b"], I["d"]), comp(kind, I["f"], I["d"]), comp(kind, I["g"], I["d"]) if "g" in I else None
        res.append(f"{kind[0]}{d}:bd>=fd={geq(bd, fd)},gd>=fd={geq(gd, fd) if gd else 'n/a'},bd>=gd={geq(bd, gd) if gd else 'n/a'}")
    print(f"T minus {names[k-1]}->: " + " | ".join(res))
