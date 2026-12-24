"""Trace vs spectral-radius monotonicity for the square (4-ray) cone in R^3.

K = cone{(1,0,1), (-1,0,1), (0,1,1), (0,-1,1)}  (non-simplicial).
1. A K-automorphism with negative trace exists (rotation by pi about the axis), so
   tr(X D) >= 0 fails for K-nonnegative X, D: the orthant trace argument breaks.
2. Random test: if A - B and B are K-nonnegative then rho(A) >= rho(B)
   (Krein-Rutman / Berman-Plemmons monotonicity), and for K-irreducible A with A != B
   the inequality is strict.
"""
import numpy as np

R = np.array([[1, 0, 1], [-1, 0, 1], [0, 1, 1], [0, -1, 1]], float).T   # rays as columns
# facet normals of K (generators of K*)
F = np.array([[1, 1, 1], [1, -1, 1], [-1, 1, 1], [-1, -1, 1]], float)  # rows: phi with phi.r >= 0


def knonneg(M, tol=1e-9):
    return np.all(F @ M @ R >= -tol)


rot = np.diag([-1.0, -1.0, 1.0])
print('rotation by pi is K-nonnegative:', knonneg(rot), ' trace =', np.trace(rot))
print('tr(rot * I) =', np.trace(rot @ np.eye(3)), '< 0  => trace monotonicity fails on K')

rng = np.random.default_rng(1)


def rand_knonneg():
    # nonnegative combination of rank-one maps r phi^T (phi in K*), plus a K-automorphism
    M = sum(rng.exponential() * np.outer(R[:, rng.integers(4)], F[rng.integers(4)])
            for _ in range(rng.integers(1, 4)))
    P = [np.eye(3), rot, np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1.]])][rng.integers(3)]
    return M + rng.exponential() * P


def rho(M):
    return max(abs(np.linalg.eigvals(M)))


bad = 0
strict_fail = 0
for _ in range(20000):
    B, D = rand_knonneg(), rand_knonneg()
    A = B + D
    assert knonneg(A) and knonneg(B)
    if rho(A) < rho(B) - 1e-9:
        bad += 1
    if rho(A) <= rho(B) + 1e-12:
        strict_fail += 1
print('random pairs with rho(A) < rho(B):', bad, '/ 20000')
print('random pairs with rho(A) == rho(B) although A != B:', strict_fail)
neg = sum(np.trace(rand_knonneg() @ rand_knonneg()) < 0 for _ in range(20000))
print('random K-nonneg X, D with tr(X D) < 0:', neg, '/ 20000')
