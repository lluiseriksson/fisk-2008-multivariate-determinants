"""Pytest verification suite with adversarial negative controls.

Author: Lluis Eriksson
License: MIT
"""

from pathlib import Path
import sys
import tempfile
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check  # noqa: E402


def test_ast_zero_float_strict() -> None:
    counts = vzf.audit_ast_zero_float(ROOT / "verify" / "verify_zero_float.py")
    assert counts == (0, 0, 0)


def test_q11_d2_universal() -> None:
    res = vzf.verify_q11_d2_universal()
    assert res["d2_n6_terms"] == 50
    assert res["d2_n6_2x2_all_positive"] is True


def test_q11_n4_all_d() -> None:
    res = vzf.verify_q11_n4_all_d()
    assert res["n4_total_minors"] == 251
    assert res["n4_rem_terms"] == 52


def test_q11_n5_d3() -> None:
    res = vzf.verify_q11_n5_d3()
    assert res["n5_d3_rem_terms"] == 275
    assert res["n5_d3_rem_min"] == 1
    assert res["n5_d3_rem_max"] == 6


def test_q11_negative_regimes_and_repairs() -> None:
    res = vzf.verify_q11_negative_regimes_and_repairs()
    assert res["det_6_30"] == -43814184
    assert res["det_5_134"] == -10738698529659472309483296
    assert res["det_shift_lim"] == -1044
    assert res["det_shift_pos_neg"] is True


def test_q6_all_d() -> None:
    res = vzf.verify_q6_all_d()
    assert res["F2_f0"] == {0: 17481, 1: -7721598}
    assert res["F2_fisk"] == {0: 1760, 1: -7936}
    assert res["q6_pd_d234_pass"] is True
    assert res["q6_lin_d34567_pass"] is True


def test_q7_complete() -> None:
    res = vzf.verify_q7_complete()
    assert res["q7_deg2_F2"][(1, 0, 0)] == 6
    assert res["q7_deg3_H3"] == -2436638820312
    assert res["q7_deg3_F3_mixed"] is True
    assert res["q7_lin4_H3"] == -14814287859920656689885600000000000000


def test_hp_check_all_pass() -> None:
    assert hp_check.main() == 0


# ---------------------------------------------------------------------------
# Adversarial Negative Controls
# ---------------------------------------------------------------------------

def test_negative_control_ast_catches_float_and_math() -> None:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "bad_script.py"
        p.write_text("import math\nx = 1.5\ny = float(2)\n", encoding="utf-8")
        assert vzf.audit_ast_zero_float(p) == (1, 1, 1)


def test_negative_control_sylvester_rejects_indefinite() -> None:
    indefinite = [[1, 2], [2, 1]]
    with pytest.raises(AssertionError):
        vzf.sylvester_pd_check(indefinite)


def test_negative_control_sylvester_rejects_asymmetric() -> None:
    asym = [[5, 2], [1, 5]]
    with pytest.raises(AssertionError):
        vzf.sylvester_pd_check(asym)


def test_negative_control_hurwitz_detects_stable_polynomial() -> None:
    # (x + 1)^4 = x^4 + 4x^3 + 6x^2 + 4x + 1 is strictly Hurwitz stable: all minors > 0
    hm = vzf.hurwitz_principal_minors([1, 4, 6, 4, 1])
    assert all(h > 0 for h in hm)


def test_negative_control_mutated_d2_orbit_fails() -> None:
    # Replacing coefficient 3 by 2 in the 3-variable orbit breaks the universal d=2 identity at n=3
    a3 = vzf.build_symbolic_linear_product_a(3)
    M2_3 = [[a3.get((i, 2 - j), {}) for j in range(3)] for i in range(3)]
    det2_3 = vzf.mat_det_poly(M2_3)
    bad = {}
    for j, k in [(0, 1), (0, 2), (1, 2)]:
        bad = vzf.poly_add(bad, vzf.mono(3, [(j, 2, 1), (k, 1, 2)]), 1)
        bad = vzf.poly_add(bad, vzf.mono(3, [(j, 1, 2), (k, 2, 1)]), 1)
    bad = vzf.poly_add(bad, vzf.mono(3, [(0, 1, 1), (1, 1, 1), (2, 1, 1)]), 2)
    assert det2_3 != bad


def test_negative_control_mutated_q7_deg2_diagonal_is_stable() -> None:
    # Diagonal B, C (off-diagonal = 0) corresponds to a product of 2 linear forms,
    # where F_2(x, y, z) has all negative coefficients and is Hurwitz stable.
    A2 = [[8, 0], [0, 1]]
    B2 = [[5, 0], [0, 1]]
    C2 = [[5, 0], [0, 1]]
    f2 = vzf.det_2x2_trivariate(A2, B2, C2)
    F2 = vzf.compute_q7_Fk(f2, 2)
    assert all(v < 0 for v in F2.values())


def test_manuscript_certificate_synchronization() -> None:
    """Verify every headline integer certificate in paper/main.tex matches verified values."""
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    tex_norm = tex.replace("{,}", "").replace("- ", "-")
    required_exact_integers = [
        "-43814184",
        "-10738698529659472309483296",
        "16728822640882966920673920",
        "-1044",
        "17481",
        "-7721598",
        "1760",
        "-7936",
        "-2436638820312",
        "-14814287859920656689885600000000000000",
        "1211562",
        "-249426",
    ]
    for tok in required_exact_integers:
        assert tok in tex_norm, f"Certificate {tok} missing or mismatched in paper/main.tex"
    # Ensure the truncated 35-digit H_3 typo can never reappear
    assert "-14814287859920656689885600000000000 " not in tex_norm
    assert "-14814287859920656689885600000000000<" not in tex_norm
