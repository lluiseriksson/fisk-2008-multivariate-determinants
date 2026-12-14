# Complete Classification of Fisk's Question 11 and Refutation of Fisk's Questions 6 and 7 on Multivariate Stability Determinants

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript and full five-layer formal and computational verification suite resolving Questions 6, 7, and 11 from Steve Fisk's 2008 monograph *Questions about determinants and polynomials* (arXiv:0808.1850).

## Summary of Main Theorems

1. **Theorem 1 (Complete Classification of Fisk's Question 11):** For positive linear products $f(x, y) = \prod_{k=1}^n (x + b_k y + c_k)$ ($b_k, c_k > 0$), the $(d+1)\times(d+1)$ coefficient matrix $M^{(d)}(f) = (a_{i, d-j})_{0 \le i,j \le d}$ is totally nonnegative for all $b_k, c_k > 0$ if and only if $d \le 2$, or $n \le 4$, or $(n, d) = (5, 3)$. Even in the shifted univariate subclass $b_k \equiv 1$, total nonnegativity fails at $d = 5$; conversely, fixing all $c_k$ equal or all ratios $b_k / c_k$ equal restores total nonnegativity for all $(n, d)$ via shifted Pascal submatrices.
2. **Theorem 2 (Refutation of Fisk's Question 6 for All $d \ge 2$):** An exact column-reversal bridge connects Questions 6 and 11, and an explicit rank-2 base pencil combined with the inductive lift $f \mapsto (1 + Lx + y)f$ refutes Question 6 on $\mathcal{P}_2^+$ for every integer $d \ge 2$. Question 6 also fails on positive linear products for $d \in \{3, 4, 5, 6, 7\}$ (while $d = 1$ coincides with Fisk's open Question 5).
3. **Theorem 3 (Complete Refutation of Fisk's Question 7):** Both claims of Question 7 (Hurwitz stability at $k = 2$ and uniform coefficient sign for all $k$) fail already at the sharp minimal degree $\deg(f) = 2$ via explicit $2\times 2$ positive definite pencils, simultaneously for $k = 2$ and $k = 3$ at $\deg(f) = 3$ via a single rank-1-perturbed identity triple, and even on positive linear products at $n = 4, k = 2$.

## Five-Layer Verification Suite

* **Layer 1 (`verify/verify_zero_float.py`):** Exact integer and rational verifier with self-enforced AST audit `(0, 0, 0)` (zero float literals, zero float/complex calls, zero numerical imports).
* **Layer 2 (`verify/hp_check.py`):** Independent 60-digit `mpmath` audit of determinants, matrix eigenvalues, and polynomial roots (`HP_ALL_PASS`).
* **Layer 3 (`tests/test_fisk_verification.py`):** `pytest -W error` suite covering all theorems and six adversarial negative controls.
* **Layer 4 (`lean/FiskMultivariate.lean` & `lean/AuditAxioms.lean`):** Standalone `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice`, all 21 theorems within `{propext, Quot.sound}`).
* **Layer 5 (`paper/main.tex` & `paper/main.pdf`):** Complete manuscript compiled cleanly with zero LaTeX warnings.

## Reproducing Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build FiskMultivariate && lake env lean AuditAxioms.lean
```
