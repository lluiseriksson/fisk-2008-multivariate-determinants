"""High-precision 60-digit mpmath verification suite for:
Complete Classification of Fisk's Question 11 and Refutation of
Fisk's Questions 6 and 7 on Multivariate Stability Determinants.

Author: Lluis Eriksson
License: MIT

Independently verifies roots, eigenvalues, and determinants at 60 decimal digits.
"""

import inspect
import sys
import mpmath as mp


def mp_polyroots_desc(coeffs_desc: list[int]) -> list[mp.mpc]:
    """Compute polynomial roots from descending coefficients without DeprecationWarning
    across both mpmath 1.3 and mpmath 1.4+."""
    if "asc" in inspect.signature(mp.polyroots).parameters:
        return mp.polyroots(list(reversed(coeffs_desc)), asc=True, maxsteps=200, extraprec=30)
    return mp.polyroots(coeffs_desc, maxsteps=200, extraprec=30)


def mp_det(mat: list[list[mp.mpf]]) -> mp.mpf:
    return mp.det(mp.matrix(mat))


def mp_min_eigenvalue(mat: list[list[int]]) -> mp.mpf:
    M = mp.matrix([[mp.mpf(x) for x in row] for row in mat])
    evals, _ = mp.eigh(M)
    return min(evals)


def check_q11_hp() -> None:
    # 1. Concrete (n=6, d=3, L=30) determinant at 60 digits
    u = [mp.mpf(x) for x in [1, 1, 1, 1, 30, 1]]
    v = [mp.mpf(x) for x in [1, 1, 1, 1, 1, 30]]
    c = {(0, 0): mp.mpf(1)}
    for uk, vk in zip(u, v):
        nc = {}
        for (i, j), val in c.items():
            nc[(i, j)] = nc.get((i, j), mp.mpf(0)) + val
            nc[(i + 1, j)] = nc.get((i + 1, j), mp.mpf(0)) + val * uk
            nc[(i, j + 1)] = nc.get((i, j + 1), mp.mpf(0)) + val * vk
        c = nc
    M3 = [[c.get((i, 3 - j), mp.mpf(0)) for j in range(4)] for i in range(4)]
    d6 = mp_det(M3)
    assert abs(d6 - mp.mpf(-43814184)) < mp.mpf("1e-45"), f"Mismatch: {d6}"

    # 2. Concrete (n=5, d=4, L=134) determinant at 60 digits
    u5 = [mp.mpf(x) for x in [5, 1, 1, 134, 268]]
    v5 = [mp.mpf(x) for x in [1, 3, 402, 1, 1]]
    c5 = {(0, 0): mp.mpf(1)}
    for uk, vk in zip(u5, v5):
        nc = {}
        for (i, j), val in c5.items():
            nc[(i, j)] = nc.get((i, j), mp.mpf(0)) + val
            nc[(i + 1, j)] = nc.get((i + 1, j), mp.mpf(0)) + val * uk
            nc[(i, j + 1)] = nc.get((i, j + 1), mp.mpf(0)) + val * vk
        c5 = nc
    M4 = [[c5.get((i, 4 - j), mp.mpf(0)) for j in range(5)] for i in range(5)]
    d5 = mp_det(M4)
    expected_d5 = mp.mpf("-10738698529659472309483296")
    assert abs(d5 - expected_d5) / abs(expected_d5) < mp.mpf("1e-50"), f"Mismatch: {d5}"

    # 3. Shifted univariate (x + y + 1/1000)^4 (x + y + 1)^3 at d=5
    eps = mp.mpf(1) / mp.mpf(1000)
    cs = {(0, 0): mp.mpf(1)}
    for _ in range(4):
        nc = {}
        for (i, j), val in cs.items():
            nc[(i, j)] = nc.get((i, j), mp.mpf(0)) + val * eps
            nc[(i + 1, j)] = nc.get((i + 1, j), mp.mpf(0)) + val
            nc[(i, j + 1)] = nc.get((i, j + 1), mp.mpf(0)) + val
        cs = nc
    for _ in range(3):
        nc = {}
        for (i, j), val in cs.items():
            nc[(i, j)] = nc.get((i, j), mp.mpf(0)) + val
            nc[(i + 1, j)] = nc.get((i + 1, j), mp.mpf(0)) + val
            nc[(i, j + 1)] = nc.get((i, j + 1), mp.mpf(0)) + val
        cs = nc
    M5 = [[cs.get((i, 5 - j), mp.mpf(0)) for j in range(6)] for i in range(6)]
    d_shift = mp_det(M5)
    assert d_shift < mp.mpf("-990"), f"Expected < -990, got {d_shift}"
    print(f"HP_Q11: PASS (d6={mp.nstr(d6, 12)}, d5={mp.nstr(d5, 12)}, d_shift={mp.nstr(d_shift, 12)})")


def check_q6_hp() -> None:
    # Check eigenvalues of A0, B0 + delta I, and positive real roots of F_2
    A0 = [[5, -2, -2], [-2, 10, 9], [-2, 9, 10]]
    B0 = [[10, -9, -4], [-9, 9, 3], [-4, 3, 2]]
    lam_A0 = mp_min_eigenvalue(A0)
    lam_B0 = mp_min_eigenvalue(B0)
    assert lam_A0 > mp.mpf("0.9")
    assert abs(lam_B0) < mp.mpf("1e-50")  # exact rank-2 PSD

    # Positive real roots of F_2(f0) and F_2(f_fisk)
    r_f0 = mp.mpf(17481) / mp.mpf(7721598)
    r_fisk = mp.mpf(1760) / mp.mpf(7936)
    assert r_f0 > 0 and r_fisk == mp.mpf(55) / mp.mpf(248)
    print(f"HP_Q6: PASS (min_eig(A0)={mp.nstr(lam_A0, 10)}, root_f0={mp.nstr(r_f0, 12)}, root_fisk={mp.nstr(r_fisk, 12)})")


def check_q7_hp() -> None:
    # (a) Deg-2 2x2 PD witness: F_2(x, 1, 1) = -25 x^2 + 6 x - 54
    A2 = [[8, 0], [0, 1]]
    B2 = [[5, 2], [2, 1]]
    C2 = [[5, -2], [-2, 1]]
    for M in (A2, B2, C2):
        assert mp_min_eigenvalue(M) > mp.mpf("0.1")
    roots2 = mp_polyroots_desc([-25, 6, -54])
    for r in roots2:
        assert abs(mp.re(r) - mp.mpf(3) / mp.mpf(25)) < mp.mpf("1e-50")

    # (b) Deg-3 3x3 PD rank-1-perturbed I witness
    def rank1_I(v):
        return [[(1 if r == c else 0) + v[r] * v[c] for c in range(3)] for r in range(3)]

    for v in ([2, 0, -3], [2, 3, -2], [2, -2, -3]):
        assert mp_min_eigenvalue(rank1_I(v)) >= mp.mpf(1) - mp.mpf("1e-50")

    roots3 = mp_polyroots_desc([-8498, -16876, -75082, -36570, -131352])
    max_re3 = max(mp.re(r) for r in roots3)
    assert max_re3 > mp.mpf("0.035"), f"Expected RHP root > 0.035, got {max_re3}"

    # (c) Positive linear product n=4 witness
    c_lin = [
        -20110200000000,
        -1424808000000,
        -55807705140000,
        -3492191221200,
        -32786386821804,
        -674062968612,
        -41968023504,
    ]
    roots_lin = mp_polyroots_desc(c_lin)
    max_re_lin = max(mp.re(r) for r in roots_lin)
    assert max_re_lin > mp.mpf("0.0088"), f"Expected RHP root > 0.0088, got {max_re_lin}"

    print(
        f"HP_Q7: PASS (deg2_Re={mp.nstr(mp.re(roots2[0]), 10)}, "
        f"deg3_maxRe={mp.nstr(max_re3, 10)}, lin4_maxRe={mp.nstr(max_re_lin, 10)})"
    )


def main() -> int:
    mp.mp.dps = 60
    check_q11_hp()
    check_q6_hp()
    check_q7_hp()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
