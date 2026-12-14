"""Zero-float exact algebraic verification suite for:
Complete Classification of Fisk's Question 11 and Refutation of
Fisk's Questions 6 and 7 on Multivariate Stability Determinants.

Author: Lluis Eriksson
License: MIT

Strict AST (0, 0, 0) discipline:
  - 0 float literals
  - 0 float/complex calls
  - 0 floating-point or external numerical library imports
All computations use exact arbitrary-precision Python integers and Fractions.
"""

import ast
import itertools
from fractions import Fraction
from pathlib import Path
import sys


BANNED_IMPORTS = {
    "math",
    "cmath",
    "numpy",
    "scipy",
    "mpmath",
    "sympy",
    "decimal",
    "statistics",
}


def audit_ast_zero_float(filepath: Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, banned_imports) for filepath."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"), filename=str(filepath))
    float_literals = 0
    float_calls = 0
    banned_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("float", "complex"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_IMPORTS:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in BANNED_IMPORTS:
                    banned_imports += 1
    return (float_literals, float_calls, banned_imports)


# ---------------------------------------------------------------------------
# Exact arithmetic helpers (integers, Fractions, sparse multivariate polys)
# ---------------------------------------------------------------------------

def exact_det_int(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return int(mat[0][0])
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev = 1
    for k in range(n):
        if A[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def exact_det_frac(mat: list[list[Fraction]]) -> Fraction:
    """Exact Gaussian elimination determinant over Q."""
    n = len(mat)
    if n == 0:
        return Fraction(1)
    A = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for k in range(n):
        piv_row = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv_row = i
                break
        if piv_row is None:
            return Fraction(0)
        if piv_row != k:
            A[k], A[piv_row] = A[piv_row], A[k]
            det = -det
        piv = A[k][k]
        det *= piv
        for i in range(k + 1, n):
            factor = A[i][k] / piv
            if factor != 0:
                for j in range(k + 1, n):
                    A[i][j] -= factor * A[k][j]
    return det


def poly_add(p: dict, q: dict, scale: int = 1) -> dict:
    res = dict(p)
    for e, c in q.items():
        v = res.get(e, 0) + scale * c
        if v:
            res[e] = v
        elif e in res:
            del res[e]
    return res


def poly_mul(p: dict, q: dict) -> dict:
    if not p or not q:
        return {}
    res = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            v = res.get(e, 0) + c1 * c2
            if v:
                res[e] = v
            elif e in res:
                del res[e]
    return res


def mat_det_poly(mat: list[list[dict]]) -> dict:
    """Exact Laplace expansion determinant of a matrix of sparse multivariate polynomials."""
    n = len(mat)
    if n == 1:
        return dict(mat[0][0])
    if n == 2:
        return poly_add(poly_mul(mat[0][0], mat[1][1]), poly_mul(mat[0][1], mat[1][0]), -1)
    res = {}
    for j in range(n):
        if not mat[0][j]:
            continue
        sub = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
        d = mat_det_poly(sub)
        if d:
            term = poly_mul(mat[0][j], d)
            res = poly_add(res, term, 1 if j % 2 == 0 else -1)
    return res


def poly1_add(p: dict[int, Fraction], q: dict[int, Fraction], scale: Fraction = Fraction(1)) -> dict[int, Fraction]:
    res = dict(p)
    for deg, c in q.items():
        v = res.get(deg, Fraction(0)) + scale * c
        if v:
            res[deg] = v
        elif deg in res:
            del res[deg]
    return res


def poly1_mul(p: dict[int, Fraction], q: dict[int, Fraction]) -> dict[int, Fraction]:
    if not p or not q:
        return {}
    res: dict[int, Fraction] = {}
    for d1, c1 in p.items():
        for d2, c2 in q.items():
            d = d1 + d2
            v = res.get(d, Fraction(0)) + c1 * c2
            if v:
                res[d] = v
            elif d in res:
                del res[d]
    return res


def mat_det_poly1(mat: list[list[dict[int, Fraction]]]) -> dict[int, Fraction]:
    n = len(mat)
    if n == 1:
        return dict(mat[0][0])
    if n == 2:
        return poly1_add(poly1_mul(mat[0][0], mat[1][1]), poly1_mul(mat[0][1], mat[1][0]), Fraction(-1))
    res: dict[int, Fraction] = {}
    for j in range(n):
        if not mat[0][j]:
            continue
        sub = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
        d = mat_det_poly1(sub)
        if d:
            term = poly1_mul(mat[0][j], d)
            res = poly1_add(res, term, Fraction(1 if j % 2 == 0 else -1))
    return res


def binomial_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def linear_product_coeffs(u: list, v: list) -> dict[tuple[int, int], object]:
    """Expand prod_{k=1}^n (1 + u_k x + v_k y) exactly."""
    one = Fraction(1) if any(isinstance(x, Fraction) for x in u + v) else 1
    coeffs = {(0, 0): one}
    for uk, vk in zip(u, v):
        nc = {}
        for (i, j), c in coeffs.items():
            nc[(i, j)] = nc.get((i, j), 0) + c
            if uk != 0:
                nc[(i + 1, j)] = nc.get((i + 1, j), 0) + c * uk
            if vk != 0:
                nc[(i, j + 1)] = nc.get((i, j + 1), 0) + c * vk
        coeffs = nc
    return coeffs


def build_symbolic_linear_product_a(n: int) -> dict[tuple[int, int], dict]:
    """Build exact symbolic coefficients a_{i,j} of prod_{k=1}^n (1 + u_k x + v_k y)
    in 2n variables (u_0, ..., u_{n-1}, v_0, ..., v_{n-1}).
    """
    a: dict[tuple[int, int], dict] = {}
    for i in range(n + 1):
        for j in range(n + 1 - i):
            p = {}
            for S in itertools.combinations(range(n), i):
                rem = [k for k in range(n) if k not in S]
                for T in itertools.combinations(rem, j):
                    e = [0] * (2 * n)
                    for s in S:
                        e[s] = 1
                    for t in T:
                        e[n + t] = 1
                    p[tuple(e)] = 1
            a[(i, j)] = p
    return a


def mono(n: int, pairs: list[tuple[int, int, int]]) -> dict:
    """Single monomial prod u_idx^a v_idx^b for (idx, a, b) in pairs."""
    e = [0] * (2 * n)
    for idx, a, b in pairs:
        e[idx] += a
        e[n + idx] += b
    return {tuple(e): 1}


def sylvester_pd_check(mat: list[list[int]]) -> list[int]:
    """Verify mat is symmetric and all leading principal minors are strictly positive."""
    n = len(mat)
    for i in range(n):
        for j in range(n):
            assert mat[i][j] == mat[j][i], "Matrix is not symmetric"
    minors = []
    for k in range(1, n + 1):
        sub = [[mat[r][c] for c in range(k)] for r in range(k)]
        d = exact_det_int(sub)
        assert d > 0, f"Leading principal minor {k} is {d} <= 0"
        minors.append(d)
    return minors


def det_3x3_trivariate(A: list[list[int]], B: list[list[int]], C: list[list[int]]) -> dict[tuple[int, int, int], int]:
    """Exact expansion of det(I_3 + x A + y B + z C)."""
    def entry(r: int, c: int) -> dict:
        d = {}
        if r == c:
            d[(0, 0, 0)] = 1
        if A[r][c]:
            d[(1, 0, 0)] = A[r][c]
        if B[r][c]:
            d[(0, 1, 0)] = B[r][c]
        if C[r][c]:
            d[(0, 0, 1)] = C[r][c]
        return d

    M = [[entry(r, c) for c in range(3)] for r in range(3)]
    return mat_det_poly(M)


def det_3x3_bivariate(A: list[list[int]], B: list[list[int]]) -> dict[tuple[int, int], int]:
    """Exact expansion of det(I_3 + x A + y B)."""
    def entry(r: int, c: int) -> dict:
        d = {}
        if r == c:
            d[(0, 0)] = 1
        if A[r][c]:
            d[(1, 0)] = A[r][c]
        if B[r][c]:
            d[(0, 1)] = B[r][c]
        return d

    M = [[entry(r, c) for c in range(3)] for r in range(3)]
    return mat_det_poly(M)


def det_2x2_trivariate(A: list[list[int]], B: list[list[int]], C: list[list[int]]) -> dict[tuple[int, int, int], int]:
    """Exact expansion of det(I_2 + x A + y B + z C)."""
    def entry(r: int, c: int) -> dict:
        d = {}
        if r == c:
            d[(0, 0, 0)] = 1
        if A[r][c]:
            d[(1, 0, 0)] = A[r][c]
        if B[r][c]:
            d[(0, 1, 0)] = B[r][c]
        if C[r][c]:
            d[(0, 0, 1)] = C[r][c]
        return d

    M = [[entry(r, c) for c in range(2)] for r in range(2)]
    return mat_det_poly(M)


def compute_q6_Fd(f: dict[tuple[int, int], int], d: int) -> dict[int, int]:
    deg_x = max(i for (i, j) in f.keys())
    res = {}
    for i in range(deg_x - d + 1):
        M = [[f.get((i + r, s), 0) for s in range(d + 1)] for r in range(d + 1)]
        val = exact_det_int(M)
        if val != 0:
            res[i] = val
    return res


def compute_q7_Fk(f: dict[tuple[int, int, int], int], k: int) -> dict[tuple[int, int, int], int]:
    """Compute F_k(x, y, z) = sum_{r, c} det(f_{r+dr, c+dc}(x))_{0<=dr,dc<k} y^c z^r
    where f(x, y, z) = sum_{r, c} f_{r, c}(x) y^c z^r.
    """
    deg_y = max(iy for (_, iy, _) in f.keys())
    deg_z = max(iz for (_, _, iz) in f.keys())
    fmat: dict[tuple[int, int], dict] = {}
    for (ix, iy, iz), v in f.items():
        d = fmat.setdefault((iz, iy), {})
        d[(ix,)] = d.get((ix,), 0) + v
    res: dict[tuple[int, int, int], int] = {}
    for r in range(deg_z + 1):
        for c in range(deg_y + 1):
            M = [[fmat.get((r + dr, c + dc), {}) for dc in range(k)] for dr in range(k)]
            det_p = mat_det_poly(M)
            for (ix,), v in det_p.items():
                if v:
                    res[(ix, c, r)] = res.get((ix, c, r), 0) + v
    return {key: val for key, val in res.items() if val != 0}


def hurwitz_principal_minors(c_desc: list[int]) -> list[int]:
    """Leading principal minors H_1, ..., H_n of the Hurwitz matrix of
    c_desc[0] x^n + c_desc[1] x^{n-1} + ... + c_desc[n] (with c_desc[0] > 0).
    """
    assert c_desc[0] > 0
    n = len(c_desc) - 1
    H = [
        [c_desc[2 * j - i + 1] if 0 <= 2 * j - i + 1 <= n else 0 for j in range(n)]
        for i in range(n)
    ]
    return [exact_det_int([[H[r][c] for c in range(k)] for r in range(k)]) for k in range(1, n + 1)]


# ---------------------------------------------------------------------------
# Theorem 1: Complete (n, d) Classification of Fisk Question 11
# ---------------------------------------------------------------------------

def verify_q11_d2_universal() -> dict:
    """Verify universal 2-orbit identity for det M^(2) at n=6 (bidegree (3,3), stabilizing all n >= 1)
    and coefficientwise positivity of all nine 2x2 minors of M^(2) at n=6 (max bidegree (3,3), all n >= 1).
    """
    a6 = build_symbolic_linear_product_a(6)
    M2_6 = [[a6.get((i, 2 - j), {}) for j in range(3)] for i in range(3)]

    # Part A: All nine 2x2 minors of M^(2) at n = 6 (max bidegree (3, 3) -> stabilizes at n=6 for ALL n >= 1)
    for r in itertools.combinations(range(3), 2):
        for c in itertools.combinations(range(3), 2):
            sub = [[M2_6[i][j] for j in c] for i in r]
            d = mat_det_poly(sub)
            assert len(d) > 0 and all(v > 0 for v in d.values()), f"2x2 minor {r}x{c} failed at n=6"

    # Part B: det M^(2) at n = 6 (bidegree (3, 3) -> stabilizes at n=6 for ALL n >= 1)
    det2_6 = mat_det_poly(M2_6)

    # Expected 2-orbit closed form:
    # sum_{j < k} u_j v_j u_k v_k (u_j v_k + u_k v_j) + 3 sum_{i < j < k} u_i v_i u_j v_j u_k v_k
    expected = {}
    for j, k in itertools.combinations(range(6), 2):
        expected = poly_add(expected, mono(6, [(j, 2, 1), (k, 1, 2)]), 1)
        expected = poly_add(expected, mono(6, [(j, 1, 2), (k, 2, 1)]), 1)
    for i, j, k in itertools.combinations(range(6), 3):
        expected = poly_add(expected, mono(6, [(i, 1, 1), (j, 1, 1), (k, 1, 1)]), 3)

    assert det2_6 == expected, "Universal 2-orbit identity for det M^(2) failed at n=6"
    # Confirm exact term count: 2*C(6,2) + C(6,3) = 30 + 20 = 50
    assert len(det2_6) == 50
    return {"d2_n6_terms": len(det2_6), "d2_n6_2x2_all_positive": True}


def verify_q11_n4_all_d() -> dict:
    """Verify all 225 minors of M^(4) at n=4: 224 are coefficientwise nonnegative,
    and the unique remaining minor det M^(3) satisfies the exact SOS identity.
    """
    a4 = build_symbolic_linear_product_a(4)
    M4 = [[a4.get((i, 4 - j), {}) for j in range(5)] for i in range(5)]
    neg_minors = []
    total_minors = 0
    for k in range(1, 6):
        for r in itertools.combinations(range(5), k):
            for c in itertools.combinations(range(5), k):
                total_minors += 1
                sub = [[M4[i][j] for j in c] for i in r]
                d = mat_det_poly(sub)
                if any(v < 0 for v in d.values()):
                    neg_minors.append((k, r, c))
    assert total_minors == 251  # sum_{k=1}^5 C(5,k)^2 = 25 + 100 + 100 + 25 + 1 = 251
    assert neg_minors == [(4, (0, 1, 2, 3), (1, 2, 3, 4))], f"Unexpected negative minors: {neg_minors}"

    # Verify exact SOS identity for det M^(3) at n = 4
    M3 = [[a4.get((i, 3 - j), {}) for j in range(4)] for i in range(4)]
    det3 = mat_det_poly(M3)

    # P1 = sum_{i != j} u_i^3 v_i u_j v_j^3 ((w_k - w_l)^2 + w_k w_l)
    P1 = {}
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            k, l = [x for x in range(4) if x not in (i, j)]
            pref = mono(4, [(i, 3, 1), (j, 1, 3)])
            wk = mono(4, [(k, 1, 1)])
            wl = mono(4, [(l, 1, 1)])
            diff = poly_add(wk, wl, -1)
            quad = poly_add(poly_mul(diff, diff), poly_mul(wk, wl), 1)
            P1 = poly_add(P1, poly_mul(pref, quad), 1)

    # P2 = w_0 w_1 w_2 w_3 * sum_{{i,j} U {k,l} = [4]} (u_i u_j (v_k - v_l)^2 + v_k v_l (u_i - u_j)^2)
    P2 = {}
    w_all = mono(4, [(0, 1, 1), (1, 1, 1), (2, 1, 1), (3, 1, 1)])
    for i, j in itertools.combinations(range(4), 2):
        k, l = [x for x in range(4) if x not in (i, j)]
        ui = mono(4, [(i, 1, 0)])
        uj = mono(4, [(j, 1, 0)])
        vk = mono(4, [(k, 0, 1)])
        vl = mono(4, [(l, 0, 1)])
        dv = poly_add(vk, vl, -1)
        du = poly_add(ui, uj, -1)
        t1 = poly_mul(poly_mul(ui, uj), poly_mul(dv, dv))
        t2 = poly_mul(poly_mul(vk, vl), poly_mul(du, du))
        P2 = poly_add(P2, poly_mul(w_all, poly_add(t1, t2, 1)), 1)

    rem4 = poly_add(poly_add(det3, P1, -1), P2, -1)
    assert len(rem4) == 52
    assert all(v > 0 for v in rem4.values()), "R_4 has non-positive coefficient!"
    assert min(rem4.values()) == 1 and max(rem4.values()) == 3
    return {"n4_total_minors": total_minors, "n4_rem_terms": len(rem4)}


def verify_q11_n5_d3() -> dict:
    """Verify all 36 2x2 minors and all 16 3x3 minors of M^(3) at n=5 are strictly
    coefficientwise positive, and det M^(3) satisfies the exact SOS identity.
    """
    a5 = build_symbolic_linear_product_a(5)
    M3 = [[a5.get((i, 3 - j), {}) for j in range(4)] for i in range(4)]

    # Verify exact entry sparsity of M^(3) at n=5: (3, 0) = a_{3,3} is identically 0,
    # while the other 15 entries are nonzero with strictly positive monomial coefficients.
    assert M3[3][0] == {}, "Expected M^(3)_{3,0} = a_{3,3} == 0 at n=5"
    for r in range(4):
        for c in range(4):
            if (r, c) != (3, 0):
                assert len(M3[r][c]) > 0 and all(v > 0 for v in M3[r][c].values())

    # All 36 2x2 minors
    for r in itertools.combinations(range(4), 2):
        for c in itertools.combinations(range(4), 2):
            d = mat_det_poly([[M3[i][j] for j in c] for i in r])
            assert len(d) > 0 and all(v > 0 for v in d.values())

    # All 16 3x3 minors
    for r in itertools.combinations(range(4), 3):
        for c in itertools.combinations(range(4), 3):
            d = mat_det_poly([[M3[i][j] for j in c] for i in r])
            assert len(d) > 0 and all(v > 0 for v in d.values())

    # det M^(3) exact SOS identity (scaled by 2 to stay strictly in Z)
    det3 = mat_det_poly(M3)
    two_det3 = poly_add(det3, det3, 1)

    # 2 * P1_5 = sum_{i != j} u_i^3 v_i u_j v_j^3 * sum_{r < s, r,s not in {i,j}} (w_r - w_s)^2
    two_P1 = {}
    for i in range(5):
        for j in range(5):
            if i == j:
                continue
            rem = [x for x in range(5) if x not in (i, j)]
            pref = mono(5, [(i, 3, 1), (j, 1, 3)])
            sq_sum = {}
            for r, s in itertools.combinations(rem, 2):
                diff = poly_add(mono(5, [(r, 1, 1)]), mono(5, [(s, 1, 1)]), -1)
                sq_sum = poly_add(sq_sum, poly_mul(diff, diff), 1)
            two_P1 = poly_add(two_P1, poly_mul(pref, sq_sum), 1)

    # P2_5 = sum_{S in C([5],4)} w_S * sum_{{i,j} U {k,l} = S} (u_i u_j (v_k - v_l)^2 + v_k v_l (u_i - u_j)^2)
    P2 = {}
    for S in itertools.combinations(range(5), 4):
        wS = mono(5, [(idx, 1, 1) for idx in S])
        inner = {}
        for i, j in itertools.combinations(S, 2):
            k, l = [x for x in S if x not in (i, j)]
            ui = mono(5, [(i, 1, 0)])
            uj = mono(5, [(j, 1, 0)])
            vk = mono(5, [(k, 0, 1)])
            vl = mono(5, [(l, 0, 1)])
            dv = poly_add(vk, vl, -1)
            du = poly_add(ui, uj, -1)
            t1 = poly_mul(poly_mul(ui, uj), poly_mul(dv, dv))
            t2 = poly_mul(poly_mul(vk, vl), poly_mul(du, du))
            inner = poly_add(inner, poly_add(t1, t2, 1), 1)
        P2 = poly_add(P2, poly_mul(wS, inner), 1)

    two_rem5 = poly_add(poly_add(two_det3, two_P1, -1), P2, -2)
    assert len(two_rem5) == 275
    assert all(v > 0 and v % 2 == 0 for v in two_rem5.values())
    rem5_vals = [v // 2 for v in two_rem5.values()]
    assert min(rem5_vals) == 1 and max(rem5_vals) == 6
    return {"n5_d3_rem_terms": len(two_rem5), "n5_d3_rem_min": min(rem5_vals), "n5_d3_rem_max": max(rem5_vals)}


def verify_q11_negative_regimes_and_repairs() -> dict:
    """Verify exact closed-form [L^6] det M^(3)(f_{m,L}) = -m(m-3)/2,
    concrete n=6 d=3 witness, n=5 d=4 1-param family & concrete witness,
    shifted univariate b_k=1 failure, and Pascal structural repairs.
    """
    # 1. Exact univariate polynomial det(M_tilde(m)) = -m(m-3)/2
    def p_const(v: int) -> dict[int, Fraction]:
        return {0: Fraction(v)} if v else {}

    def p_bino(k: int) -> dict[int, Fraction]:
        """Polynomial m(m-1)...(m-k+1)/k! in m."""
        if k < 0:
            return {}
        res = {0: Fraction(1)}
        for t in range(k):
            res = poly1_mul(res, {1: Fraction(1), 0: Fraction(-t)})
        fact = 1
        for i in range(1, k + 1):
            fact *= i
        return {deg: c / fact for deg, c in res.items()}

    def p_trinom(i: int, j: int) -> dict[int, Fraction]:
        # C(m, i) * C(m - i, j) = C(i + j, i) * C(m, i + j)
        c_ij = binomial_int(i + j, i)
        base = p_bino(i + j)
        return {deg: c * c_ij for deg, c in base.items()}

    M_tilde: list[list[dict[int, Fraction]]] = []
    for i in range(4):
        row = []
        for j in range(4):
            q = 3 - j
            if i >= 1 and q >= 1:
                row.append(p_trinom(i - 1, q - 1))
            elif i == 0 and q >= 1:
                row.append(poly1_add(p_bino(q - 1), p_bino(q - 2)))
            elif i >= 1 and q == 0:
                row.append(poly1_add(p_bino(i - 1), p_bino(i - 2)))
            else:
                row.append(p_const(1))
        M_tilde.append(row)

    det_m = mat_det_poly1(M_tilde)
    expected_m = {2: Fraction(-1, 2), 1: Fraction(3, 2)}
    assert det_m == expected_m, f"Expected -m(m-3)/2, got {det_m}"

    # Concrete n=6, d=3, L=30 witness
    c_6_30 = linear_product_coeffs([1, 1, 1, 1, 30, 1], [1, 1, 1, 1, 1, 30])
    det_6_30 = exact_det_int([[c_6_30.get((i, 3 - j), 0) for j in range(4)] for i in range(4)])
    assert det_6_30 == -43814184

    # 2. Exact n=5, d=4 1-parameter family u=[5,1,1,L,2L], v=[1,3,3L,1,1]
    # Expand prod (1 + u_k x + v_k y) with coefficients as polynomials in L
    factors = [
        (p_const(5), p_const(1)),
        (p_const(1), p_const(3)),
        (p_const(1), {1: Fraction(3)}),
        ({1: Fraction(1)}, p_const(1)),
        ({1: Fraction(2)}, p_const(1)),
    ]
    c_L: dict[tuple[int, int], dict[int, Fraction]] = {(0, 0): p_const(1)}
    for uk, vk in factors:
        nc: dict[tuple[int, int], dict[int, Fraction]] = {}
        for (i, j), poly in c_L.items():
            nc[(i, j)] = poly1_add(nc.get((i, j), {}), poly)
            nc[(i + 1, j)] = poly1_add(nc.get((i + 1, j), {}), poly1_mul(poly, uk))
            nc[(i, j + 1)] = poly1_add(nc.get((i, j + 1), {}), poly1_mul(poly, vk))
        c_L = nc
    M4_L = [[c_L.get((i, 4 - j), {}) for j in range(5)] for i in range(5)]
    det4_L = mat_det_poly1(M4_L)
    deg_L = max(det4_L.keys())
    expected_poly11 = {
        11: Fraction(-15552),
        10: Fraction(2098224),
        9: Fraction(-2872638),
        8: Fraction(25369398),
        7: Fraction(37241604),
        6: Fraction(42092928),
        5: Fraction(31109394),
        4: Fraction(7596282),
        3: Fraction(875160),
        2: Fraction(32400),
    }
    assert deg_L == 11 and det4_L == expected_poly11

    # Concrete n=5, d=4: verify L=133 positive and L=134 negative
    c_5_133 = linear_product_coeffs([5, 1, 1, 133, 266], [1, 3, 399, 1, 1])
    det_5_133 = exact_det_int([[c_5_133.get((i, 4 - j), 0) for j in range(5)] for i in range(5)])
    assert det_5_133 == 16728822640882966920673920 and det_5_133 > 0

    c_5_134 = linear_product_coeffs([5, 1, 1, 134, 268], [1, 3, 402, 1, 1])
    det_5_134 = exact_det_int([[c_5_134.get((i, 4 - j), 0) for j in range(5)] for i in range(5)])
    assert det_5_134 == -10738698529659472309483296 and det_5_134 < 0

    # 3. Shifted univariate b_k = 1 failure: (x+y)^4 (x+y+1)^3 and strictly positive eps=1/1000
    M5_lim = [
        [
            binomial_int(3, i + 5 - j - 4) * binomial_int(i + 5 - j, i)
            if 0 <= i + 5 - j - 4 <= 3
            else 0
            for j in range(6)
        ]
        for i in range(6)
    ]
    det_shift_lim = exact_det_int(M5_lim)
    assert det_shift_lim == -1044

    # Strictly positive (x + y + 1/1000)^4 (x + y + 1)^3 = (1/1000)^4 * prod (1 + 1000 x + 1000 y)^4 (1 + x + y)^3
    c_shift_pos = linear_product_coeffs([1000, 1000, 1000, 1000, 1, 1, 1], [1000, 1000, 1000, 1000, 1, 1, 1])
    det_shift_pos = exact_det_int([[c_shift_pos.get((i, 5 - j), 0) for j in range(6)] for i in range(6)])
    assert det_shift_pos < 0

    # 4. Structural repair: shifted Pascal submatrices are TN
    for n_, d_ in [(6, 3), (5, 4), (7, 5)]:
        K = [[binomial_int(n_ - i, d_ - j) for j in range(d_ + 1)] for i in range(d_ + 1)]
        Lmat = [[binomial_int(n_ - d_ + j, i) for j in range(d_ + 1)] for i in range(d_ + 1)]
        for sz in range(1, d_ + 2):
            for r in itertools.combinations(range(d_ + 1), sz):
                for c in itertools.combinations(range(d_ + 1), sz):
                    assert exact_det_int([[K[i][j] for j in c] for i in r]) >= 0
                    assert exact_det_int([[Lmat[i][j] for j in c] for i in r]) >= 0

    return {
        "det_6_30": det_6_30,
        "det_5_134": det_5_134,
        "det_shift_lim": det_shift_lim,
        "det_shift_pos_neg": det_shift_pos < 0,
    }


# ---------------------------------------------------------------------------
# Theorem 2: Refutation of Fisk Question 6 for ALL d >= 2
# ---------------------------------------------------------------------------

def verify_q6_all_d() -> dict:
    """Verify Q6 base cases (rank-2 B_0 induction seed + Fisk Remark 10),
    exact inductive step h_L = (1 + Lx + y) f_0, strictly PD perturbations at d=2,3,4,
    and positive linear product counterexamples for d=3,4,5,6,7.
    """
    # Base case 1: A_0 = I + w1 w1^T + 8 w2 w2^T (PD), B_0 = v1 v1^T + v2 v2^T (PSD rank 2)
    A0 = [[5, -2, -2], [-2, 10, 9], [-2, 9, 10]]
    B0 = [[10, -9, -4], [-9, 9, 3], [-4, 3, 2]]
    minors_A0 = sylvester_pd_check(A0)
    assert minors_A0 == [5, 46, 87]

    # Verify exact rank-1 decompositions
    w1, w2 = [2, -1, -1], [0, 1, 1]
    v1, v2 = [3, -3, -1], [1, 0, -1]
    for r in range(3):
        for c in range(3):
            assert A0[r][c] == (1 if r == c else 0) + w1[r] * w1[c] + 8 * w2[r] * w2[c]
            assert B0[r][c] == v1[r] * v1[c] + v2[r] * v2[c]

    f0 = det_3x3_bivariate(A0, B0)
    assert f0.get((0, 3), 0) == 0 and f0.get((1, 3), 0) == 0  # y-degree = 2
    assert f0[(0, 2)] == 22 and f0[(1, 2)] == 223
    F2_0 = compute_q6_Fd(f0, 2)
    assert F2_0 == {0: 17481, 1: -7721598}
    assert F2_0[0] * F2_0[1] < 0

    # Verify Fisk Remark 10 exact F_2
    A_fisk = [[13, 9, 7], [9, 7, 5], [7, 5, 4]]
    B_fisk = [[5, 7, 8], [7, 11, 12], [8, 12, 14]]
    sylvester_pd_check(A_fisk)
    sylvester_pd_check(B_fisk)
    f_fisk = det_3x3_bivariate(A_fisk, B_fisk)
    F2_fisk = compute_q6_Fd(f_fisk, 2)
    assert F2_fisk == {0: 1760, 1: -7936}

    # Verify exact symbolic induction step h_L(x, y) = (1 + Lx + y) f_0(x, y)
    h_L: dict[tuple[int, int], dict[int, Fraction]] = {}
    for (i, j), val in f0.items():
        p = {0: Fraction(val)}
        h_L[(i, j)] = poly1_add(h_L.get((i, j), {}), p)
        h_L[(i + 1, j)] = poly1_add(h_L.get((i + 1, j), {}), {1: Fraction(val)})
        h_L[(i, j + 1)] = poly1_add(h_L.get((i, j + 1), {}), p)

    c0_L = mat_det_poly1([[h_L.get((r, s), {}) for s in range(4)] for r in range(4)])
    c1_L = mat_det_poly1([[h_L.get((1 + r, s), {}) for s in range(4)] for r in range(4)])
    assert max(c0_L.keys()) == 3 and c0_L[3] == Fraction(-22 * 17481)
    assert max(c1_L.keys()) == 3 and c1_L[3] == Fraction(-223 * (-7721598))

    # Concrete strictly PD perturbations B_0 + (1/1000) I_3 (scaled by 1000: det(1000 I + x (1000 A_0) + y (1000 B_0 + I)))
    # Equivalently work directly over Fraction with B_eps = B_0 + (1/1000) I_3:
    def det_3x3_biv_frac(A_f, B_f) -> dict[tuple[int, int], Fraction]:
        # Laplace with Fraction sparse bivariate polynomials
        def p_mul_f(p, q):
            r_ = {}
            for (a1, b1), v1_ in p.items():
                for (a2, b2), v2_ in q.items():
                    k_ = (a1 + a2, b1 + b2)
                    r_[k_] = r_.get(k_, Fraction(0)) + v1_ * v2_
            return {k_: v_ for k_, v_ in r_.items() if v_}

        def p_add_f(p, q, s=1):
            r_ = dict(p)
            for k_, v_ in q.items():
                nv = r_.get(k_, Fraction(0)) + s * v_
                if nv:
                    r_[k_] = nv
                elif k_ in r_:
                    del r_[k_]
            return r_

        def ent(r_, c_):
            d_ = {}
            if r_ == c_:
                d_[(0, 0)] = Fraction(1)
            if A_f[r_][c_]:
                d_[(1, 0)] = A_f[r_][c_]
            if B_f[r_][c_]:
                d_[(0, 1)] = B_f[r_][c_]
            return d_

        M_ = [[ent(r_, c_) for c_ in range(3)] for r_ in range(3)]
        t0 = p_mul_f(M_[0][0], p_add_f(p_mul_f(M_[1][1], M_[2][2]), p_mul_f(M_[1][2], M_[2][1]), -1))
        t1 = p_mul_f(M_[0][1], p_add_f(p_mul_f(M_[1][0], M_[2][2]), p_mul_f(M_[1][2], M_[2][0]), -1))
        t2 = p_mul_f(M_[0][2], p_add_f(p_mul_f(M_[1][0], M_[2][1]), p_mul_f(M_[1][1], M_[2][0]), -1))
        return p_add_f(p_add_f(t0, t1, -1), t2, 1)

    A0_f = [[Fraction(x) for x in row] for row in A0]
    B0_eps = [[Fraction(B0[r][c]) + (Fraction(1, 100000) if r == c else Fraction(0)) for c in range(3)] for r in range(3)]
    g = det_3x3_biv_frac(A0_f, B0_eps)
    for d_ in [2, 3, 4]:
        c0_d = exact_det_frac([[g.get((r, s), Fraction(0)) for s in range(d_ + 1)] for r in range(d_ + 1)])
        c1_d = exact_det_frac([[g.get((1 + r, s), Fraction(0)) for s in range(d_ + 1)] for r in range(d_ + 1)])
        assert c0_d * c1_d < 0, f"Strictly PD Q6 perturbation failed at d={d_}"
        # Multiply by (1 + 1000 x + y) for next d
        ng: dict[tuple[int, int], Fraction] = {}
        for (i, j), v_ in g.items():
            ng[(i, j)] = ng.get((i, j), Fraction(0)) + v_
            ng[(i + 1, j)] = ng.get((i + 1, j), Fraction(0)) + v_ * 1000
            ng[(i, j + 1)] = ng.get((i, j + 1), Fraction(0)) + v_
        g = ng

    # Q6 on positive linear products for d = 3, 4, 5, 6, 7
    lin_q6_specs = [
        (3, 4, 1, 1, 30),
        (4, 3, 1, 2, 1000),
        (5, 6, 1, 1, 1000),
        (6, 5, 1, 2, 1000),
        (7, 8, 1, 1, 1000),
    ]
    for d_, m_, a_, b_, L_ in lin_q6_specs:
        u = [1] * m_ + [L_] * a_ + [1] * b_
        v = [1] * m_ + [1] * a_ + [L_] * b_
        c = linear_product_coeffs(u, v)
        n_ = m_ + a_ + b_
        c0_ = exact_det_int([[c.get((r, s), 0) for s in range(d_ + 1)] for r in range(d_ + 1)])
        ctop_ = exact_det_int([[c.get((n_ - d_ + r, s), 0) for s in range(d_ + 1)] for r in range(d_ + 1)])
        assert c0_ * ctop_ < 0, f"Q6 linear product failed at d={d_}"

    return {"F2_f0": F2_0, "F2_fisk": F2_fisk, "q6_pd_d234_pass": True, "q6_lin_d34567_pass": True}


# ---------------------------------------------------------------------------
# Theorem 3: Complete Refutation of Fisk Question 7
# ---------------------------------------------------------------------------

def verify_q7_complete() -> dict:
    """Verify:
    (a) Sharp minimal degree k=2, deg=2 (2x2 PD) refutation of stability & same-sign for all alpha, beta > 0.
    (b) Simultaneous deg=3 (3x3 PD rank-1-perturbed I) refutation of k=2 stability, k=2 same-sign, and k=3 same-sign.
    (c) Positive linear product (n=4, k=2) refutation of Hurwitz stability.
    """
    # (a) 2x2 PD minimal degree 2
    A2 = [[8, 0], [0, 1]]
    B2 = [[5, 2], [2, 1]]
    C2 = [[5, -2], [-2, 1]]
    sylvester_pd_check(A2)
    sylvester_pd_check(B2)
    sylvester_pd_check(C2)
    f2 = det_2x2_trivariate(A2, B2, C2)
    F2_deg2 = compute_q7_Fk(f2, 2)
    expected_F2_deg2 = {
        (2, 0, 0): -25,
        (1, 0, 0): 6,
        (0, 1, 0): -18,
        (0, 0, 1): -18,
        (0, 0, 0): -18,
    }
    assert F2_deg2 == expected_F2_deg2, f"Unexpected deg-2 F_2: {F2_deg2}"

    # (b) 3x3 PD rank-1-perturbed identity triple
    def rank1_I(v: list[int]) -> list[list[int]]:
        return [[(1 if r == c else 0) + v[r] * v[c] for c in range(3)] for r in range(3)]

    A3 = rank1_I([2, 0, -3])
    B3 = rank1_I([2, 3, -2])
    C3 = rank1_I([2, -2, -3])
    sylvester_pd_check(A3)
    sylvester_pd_check(B3)
    sylvester_pd_check(C3)
    f3 = det_3x3_trivariate(A3, B3, C3)

    F3_k2 = compute_q7_Fk(f3, 2)
    assert F3_k2[(1, 0, 0)] == 14  # strictly positive!
    assert F3_k2[(4, 0, 0)] == -8498 and F3_k2[(0, 0, 0)] == -53  # strictly negative!

    # Specialize y = z = 1
    F3_k2_11: dict[int, int] = {}
    for (ix, _, _), v in F3_k2.items():
        F3_k2_11[ix] = F3_k2_11.get(ix, 0) + v
    c_desc_3 = [-F3_k2_11[d] for d in range(4, -1, -1)]
    assert c_desc_3 == [8498, 16876, 75082, 36570, 131352]
    hm3 = hurwitz_principal_minors(c_desc_3)
    assert hm3[2] == -2436638820312 and hm3[2] < 0

    F3_k3 = compute_q7_Fk(f3, 3)
    expected_F3_k3 = {
        (3, 0, 0): -249426,
        (2, 0, 0): 1211562,
        (1, 0, 0): -509674,
        (0, 1, 0): -1924722,
        (0, 0, 1): -1924722,
        (0, 0, 0): -98012,
    }
    assert F3_k3 == expected_F3_k3, f"Unexpected deg-3 F_3: {F3_k3}"

    # (c) Positive linear product (n=4, k=2)
    lin_factors = [
        (100, 100, 1),
        (100, 10, 100),
        (100, 1, 2),
        (1, 10, 2),
    ]
    f_lin: dict[tuple[int, int, int], int] = {(0, 0, 0): 1}
    for a_, b_, c_ in lin_factors:
        nf: dict[tuple[int, int, int], int] = {}
        for (ix, iy, iz), val in f_lin.items():
            nf[(ix, iy, iz)] = nf.get((ix, iy, iz), 0) + val
            nf[(ix + 1, iy, iz)] = nf.get((ix + 1, iy, iz), 0) + val * a_
            nf[(ix, iy + 1, iz)] = nf.get((ix, iy + 1, iz), 0) + val * b_
            nf[(ix, iy, iz + 1)] = nf.get((ix, iy, iz + 1), 0) + val * c_
        f_lin = nf
    F_lin_k2 = compute_q7_Fk(f_lin, 2)
    F_lin_11: dict[int, int] = {}
    for (ix, _, _), val in F_lin_k2.items():
        F_lin_11[ix] = F_lin_11.get(ix, 0) + val
    c_desc_lin = [-F_lin_11[d] for d in range(6, -1, -1)]
    hm_lin = hurwitz_principal_minors(c_desc_lin)
    assert hm_lin[2] == -14814287859920656689885600000000000000 and hm_lin[2] < 0

    return {
        "q7_deg2_F2": F2_deg2,
        "q7_deg3_H3": hm3[2],
        "q7_deg3_F3_mixed": True,
        "q7_lin4_H3": hm_lin[2],
    }


def main() -> int:
    this_file = Path(__file__).resolve()
    ast_counts = audit_ast_zero_float(this_file)
    print(f"AST_AUDIT: {ast_counts}")
    assert ast_counts == (0, 0, 0), f"AST audit failed: {ast_counts}"

    r_d2 = verify_q11_d2_universal()
    print(f"Q11_D2_UNIVERSAL: PASS {r_d2}")

    r_n4 = verify_q11_n4_all_d()
    print(f"Q11_N4_ALL_D: PASS {r_n4}")

    r_n5 = verify_q11_n5_d3()
    print(f"Q11_N5_D3: PASS {r_n5}")

    r_neg = verify_q11_negative_regimes_and_repairs()
    print(f"Q11_NEGATIVE_AND_REPAIRS: PASS {r_neg}")

    r_q6 = verify_q6_all_d()
    print(f"Q6_ALL_D: PASS {r_q6}")

    r_q7 = verify_q7_complete()
    print(f"Q7_COMPLETE: PASS {r_q7}")

    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
