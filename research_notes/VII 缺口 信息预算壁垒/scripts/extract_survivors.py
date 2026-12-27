"""Extract explicit surviving non-cycle words and re-check them with VII's OWN functions.

verify_common_height.check_common_height(...) returns True iff the word is EXCLUDED.
verify_common_height.find_dual_certificate(...) returns (True, ...) iff an Eq.(13) certificate exists.
A survivor here is a word with Q > 1 for which VII's own code reports "not excluded".
"""
import math
import random
import sys

sys.path.append(r"C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\research_notes\纯对数动力学")
import verify_common_height as V  # noqa: E402  (read-only import)
from viii_depth import numerators  # noqa: E402


def gaps_to_bits(g):
    return ''.join('1' + '0' * (x - 1) for x in g)


def report(tag, S, R, g):
    N, Q = numerators(S, R, list(g))
    print(f"  [{tag}] Q={Q} (Q>1: {Q > 1})  gaps={','.join(map(str, g))}")
    print(f"        bits={gaps_to_bits(g)}")


def part1(N=20000):
    S, R = 65, 41
    ell65 = V.exact_ell(S, R)
    random.seed(2765)
    found = []
    for i in range(N):
        g = V.sample_word(S, R)
        if not V.check_common_height(S, R, g, 4, 2, use_k=10, use_monotone=False, ell_val=ell65):
            found.append((i, g))
    print(f"(65,41) VII eq.(7) top-10 at M=144 [VII reports 300/300 excluded]: "
          f"{len(found)}/{N} NOT excluded by VII's own check_common_height; first indices {[i for i, _ in found[:9]]}")
    for i, g in found[:2]:
        report(f"sample #{i}", S, R, g)
    # also with the monotone chain (8), which is strictly stronger
    random.seed(2765)
    mono = 0
    for i in range(N):
        g = V.sample_word(S, R)
        if not V.check_common_height(S, R, g, 4, 2, use_k=10, use_monotone=True, ell_val=ell65):
            mono += 1
    print(f"  with monotone chain (8): {mono}/{N} not excluded")
    random.seed(2765)
    allph = 0
    for i in range(N):
        g = V.sample_word(S, R)
        if not V.check_common_height(S, R, g, 4, 2, use_k=41, use_monotone=False, ell_val=ell65):
            allph += 1
    print(f"  using ALL 41 phases: {allph}/{N} not excluded")


def part2(N=2000):
    S, R = 485, 306
    random.seed(2765)
    found = []
    for i in range(N):
        g = V.sample_word(S, R)
        ok, _, w = V.find_dual_certificate(S, R, g, 6, 4, d=8, min_sep=5, try_pairs=False)
        if not ok:
            found.append((i, g, w))
    print(f"(485,306) VII eq.(13) LLL, d=8, sep>=5, M=5184 [VII reports 98/100]: "
          f"{len(found)}/{N} without certificate; first indices {[i for i, _, _ in found[:10]]}")
    random.seed(2765)
    found2 = []
    for i in range(N):
        g = V.sample_word(S, R)
        ok, _, w = V.find_dual_certificate(S, R, g, 7, 4, d=8, min_sep=5, try_pairs=False)
        if not ok:
            found2.append((i, g, w))
    print(f"(485,306) same at M=10368 [VII reports 100/100]: {len(found2)}/{N} without certificate; "
          f"first indices {[i for i, _, _ in found2[:10]]}")
    for i, g, w in found2[:1]:
        report(f"sample #{i}, best len(I_c)={w:.4f}", S, R, g)


def part3(N=20000):
    S, R = 65, 41
    ell65 = V.exact_ell(S, R)
    random.seed(2765)
    found = []
    for i in range(N):
        g = V.sample_word(S, R)
        ok, _, w = V.find_dual_certificate(S, R, g, 4, 3, d=6, min_sep=3, ell_val=ell65, try_pairs=True)
        if not ok:
            found.append((i, g, w))
    print(f"(65,41) VII/VIII eq.(13) LLL, d=6, sep>=3, M=432 [VII reports 300/300]: "
          f"{len(found)}/{N} without certificate; first indices {[i for i, _, _ in found[:10]]}")
    for i, g, w in found[:1]:
        report(f"sample #{i}, best len(I_c)={w:.4f}", S, R, g)


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "123"
    if "1" in which:
        part1()
    if "2" in which:
        part2()
    if "3" in which:
        part3()
