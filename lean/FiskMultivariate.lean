/-
  FiskMultivariate.lean
  Standalone Init-only Lean 4.36.0 formalization of core algebraic identities,
  positive definiteness certificates, determinant witnesses, and Routh-Hurwitz
  instability certificates for:
    "Complete Classification of Fisk's Question 11 and Refutation of
     Fisk's Questions 6 and 7 on Multivariate Stability Determinants"

  Author: Lluis Eriksson
  License: MIT
  Axioms: <= {propext, Quot.sound} (zero sorry, zero admit, zero native_decide, zero Classical.choice)
-/

namespace FiskMultivariate

/-! ## Section 0: Constructive Univariate Polynomial Ring over Int (Zero Axioms) -/

/-- Univariate polynomial in little-endian coefficient order [c_0, c_1, ...]. -/
abbrev UPoly := List Int

namespace UPoly

def eval : UPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def add : UPoly → UPoly → UPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def neg : UPoly → UPoly
  | [] => []
  | a :: p => (-a) :: neg p

def sub (p q : UPoly) : UPoly := add p (neg q)

def scale (k : Int) : UPoly → UPoly
  | [] => []
  | a :: p => (k * a) :: scale k p

def mul : UPoly → UPoly → UPoly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def const (c : Int) : UPoly := [c]
def var : UPoly := [0, 1]

theorem eval_add (p q : UPoly) (x : Int) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b q =>
      simp only [add, eval, ih q, Int.mul_add]
      omega

theorem eval_neg (p : UPoly) (x : Int) : eval (neg p) x = -(eval p x) := by
  induction p with
  | nil => simp [neg, eval]
  | cons a p ih =>
    simp only [neg, eval, ih, Int.mul_neg]
    omega

theorem eval_sub (p q : UPoly) (x : Int) : eval (sub p q) x = eval p x - eval q x := by
  rw [sub, eval_add, eval_neg]
  omega

theorem eval_scale (k : Int) (p : UPoly) (x : Int) : eval (scale k p) x = k * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons a p ih =>
    simp only [scale, eval, ih, Int.mul_add, Int.mul_left_comm k x]

theorem eval_mul (p q : UPoly) (x : Int) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale, eval, ih, Int.zero_add, Int.add_mul, Int.mul_assoc]

/-- Trim trailing zeros for canonical equality checks. -/
def trim : UPoly → UPoly
  | [] => []
  | a :: p =>
    match trim p with
    | [] =>
      match a with
      | Int.ofNat Nat.zero => []
      | Int.ofNat (Nat.succ k) => [Int.ofNat (Nat.succ k)]
      | Int.negSucc k => [Int.negSucc k]
    | t => a :: t

theorem eval_trim (p : UPoly) (x : Int) : eval (trim p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    cases ht : trim p with
    | nil =>
      have hp : eval p x = 0 := by rw [← ih, ht]; rfl
      cases a with
      | ofNat n =>
        cases n with
        | zero => dsimp only; simp [eval, hp]
        | succ k => dsimp only; simp [eval, hp]
      | negSucc k => dsimp only; simp [eval, hp]
    | cons b q =>
      have hp : eval p x = b + x * eval q x := by rw [← ih, ht]; rfl
      simp [eval, hp]

def pdet2 (a00 a01 a10 a11 : UPoly) : UPoly :=
  sub (mul a00 a11) (mul a01 a10)

def pdet3
    (a00 a01 a02 : UPoly)
    (a10 a11 a12 : UPoly)
    (a20 a21 a22 : UPoly) : UPoly :=
  add (sub (mul a00 (pdet2 a11 a12 a21 a22))
           (mul a01 (pdet2 a10 a12 a20 a22)))
      (mul a02 (pdet2 a10 a11 a20 a21))

def pdet4
    (a00 a01 a02 a03 : UPoly)
    (a10 a11 a12 a13 : UPoly)
    (a20 a21 a22 a23 : UPoly)
    (a30 a31 a32 a33 : UPoly) : UPoly :=
  sub (add (sub (mul a00 (pdet3 a11 a12 a13 a21 a22 a23 a31 a32 a33))
                (mul a01 (pdet3 a10 a12 a13 a20 a22 a23 a30 a32 a33)))
           (mul a02 (pdet3 a10 a11 a13 a20 a21 a23 a30 a31 a33)))
      (mul a03 (pdet3 a10 a11 a12 a20 a21 a22 a30 a31 a32))

end UPoly

/-- Explicit 2x2 determinant over Int. -/
def det2 (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

/-- Explicit 3x3 determinant over Int. -/
def det3
    (a00 a01 a02 : Int)
    (a10 a11 a12 : Int)
    (a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22 -
  a01 * det2 a10 a12 a20 a22 +
  a02 * det2 a10 a11 a20 a21

/-- Explicit 4x4 determinant over Int via Laplace expansion along row 0. -/
def det4
    (a00 a01 a02 a03 : Int)
    (a10 a11 a12 a13 : Int)
    (a20 a21 a22 a23 : Int)
    (a30 a31 a32 a33 : Int) : Int :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 -
  a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33 +
  a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33 -
  a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

/-- Explicit 5x5 determinant over Int via Laplace expansion along row 0. -/
def det5
    (a00 a01 a02 a03 a04 : Int)
    (a10 a11 a12 a13 a14 : Int)
    (a20 a21 a22 a23 a24 : Int)
    (a30 a31 a32 a33 a34 : Int)
    (a40 a41 a42 a43 a44 : Int) : Int :=
  a00 * det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 -
  a01 * det4 a10 a12 a13 a14 a20 a22 a23 a24 a30 a32 a33 a34 a40 a42 a43 a44 +
  a02 * det4 a10 a11 a13 a14 a20 a21 a23 a24 a30 a31 a33 a34 a40 a41 a43 a44 -
  a03 * det4 a10 a11 a12 a14 a20 a21 a22 a24 a30 a31 a32 a34 a40 a41 a42 a44 +
  a04 * det4 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a40 a41 a42 a43

/-- Explicit 6x6 determinant over Int via Laplace expansion along row 0. -/
def det6
    (a00 a01 a02 a03 a04 a05 : Int)
    (a10 a11 a12 a13 a14 a15 : Int)
    (a20 a21 a22 a23 a24 a25 : Int)
    (a30 a31 a32 a33 a34 a35 : Int)
    (a40 a41 a42 a43 a44 a45 : Int)
    (a50 a51 a52 a53 a54 a55 : Int) : Int :=
  a00 * det5 a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35 a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 -
  a01 * det5 a10 a12 a13 a14 a15 a20 a22 a23 a24 a25 a30 a32 a33 a34 a35 a40 a42 a43 a44 a45 a50 a52 a53 a54 a55 +
  a02 * det5 a10 a11 a13 a14 a15 a20 a21 a23 a24 a25 a30 a31 a33 a34 a35 a40 a41 a43 a44 a45 a50 a51 a53 a54 a55 -
  a03 * det5 a10 a11 a12 a14 a15 a20 a21 a22 a24 a25 a30 a31 a32 a34 a35 a40 a41 a42 a44 a45 a50 a51 a52 a54 a55 +
  a04 * det5 a10 a11 a12 a13 a15 a20 a21 a22 a23 a25 a30 a31 a32 a33 a35 a40 a41 a42 a43 a45 a50 a51 a52 a53 a55 -
  a05 * det5 a10 a11 a12 a13 a14 a20 a21 a22 a23 a24 a30 a31 a32 a33 a34 a40 a41 a42 a43 a44 a50 a51 a52 a53 a54

theorem eval_pdet2 (a00 a01 a10 a11 : UPoly) (x : Int) :
    UPoly.eval (UPoly.pdet2 a00 a01 a10 a11) x =
      det2 (a00.eval x) (a01.eval x) (a10.eval x) (a11.eval x) := by
  simp [UPoly.pdet2, det2, UPoly.eval_sub, UPoly.eval_mul]

theorem eval_pdet3
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : UPoly) (x : Int) :
    UPoly.eval (UPoly.pdet3 a00 a01 a02 a10 a11 a12 a20 a21 a22) x =
      det3 (a00.eval x) (a01.eval x) (a02.eval x)
           (a10.eval x) (a11.eval x) (a12.eval x)
           (a20.eval x) (a21.eval x) (a22.eval x) := by
  simp [UPoly.pdet3, det3, UPoly.eval_add, UPoly.eval_sub, UPoly.eval_mul, eval_pdet2]

theorem eval_pdet4
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : UPoly) (x : Int) :
    UPoly.eval (UPoly.pdet4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33) x =
      det4 (a00.eval x) (a01.eval x) (a02.eval x) (a03.eval x)
           (a10.eval x) (a11.eval x) (a12.eval x) (a13.eval x)
           (a20.eval x) (a21.eval x) (a22.eval x) (a23.eval x)
           (a30.eval x) (a31.eval x) (a32.eval x) (a33.eval x) := by
  simp [UPoly.pdet4, det4, UPoly.eval_add, UPoly.eval_sub, UPoly.eval_mul, eval_pdet3]

/-! ## Section 1: Universal Algebraic Positivity & Sign-Flip Identities (Question 11) -/

theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have h2 : 0 <= -x := by omega
    have h3 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_nonneg h2 h2

theorem sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have h2 : 0 < -x := by omega
    have h3 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_pos h2 h2

/-- Helper: normalize (k * a) * (l * b) = (k * l) * (a * b). -/
private theorem mul_coeff2 (k l a b : Int) : (k * a) * (l * b) = (k * l) * (a * b) := by
  rw [Int.mul_assoc, Int.mul_left_comm a l b, ← Int.mul_assoc]

/-- Quadratic form mechanism for n = 4 (m = 2): w1^2 + w2^2 - w1*w2 = (w1 - w2)^2 + w1*w2 >= 0. -/
theorem quad_m2_sos (w1 w2 : Int) :
    w1 * w1 + w2 * w2 - w1 * w2 = (w1 - w2) * (w1 - w2) + w1 * w2 := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm w2 w1]
  omega

theorem quad_m2_nonneg (w1 w2 : Int) (h1 : 0 <= w1) (h2 : 0 <= w2) :
    0 <= w1 * w1 + w2 * w2 - w1 * w2 := by
  rw [quad_m2_sos]
  have hs : 0 <= (w1 - w2) * (w1 - w2) := sq_nonneg_int (w1 - w2)
  have hp : 0 <= w1 * w2 := Int.mul_nonneg h1 h2
  omega

/-- Quadratic form mechanism for n = 5 (m = 3):
    2*(w1^2 + w2^2 + w3^2 - w1*w2 - w1*w3 - w2*w3) = (w1-w2)^2 + (w1-w3)^2 + (w2-w3)^2 >= 0. -/
theorem quad_m3_sos (w1 w2 w3 : Int) :
    2 * (w1 * w1 + w2 * w2 + w3 * w3 - w1 * w2 - w1 * w3 - w2 * w3) =
      (w1 - w2) * (w1 - w2) + (w1 - w3) * (w1 - w3) + (w2 - w3) * (w2 - w3) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add,
             Int.mul_comm w2 w1, Int.mul_comm w3 w1, Int.mul_comm w3 w2]
  omega

theorem quad_m3_nonneg (w1 w2 w3 : Int) :
    0 <= w1 * w1 + w2 * w2 + w3 * w3 - w1 * w2 - w1 * w3 - w2 * w3 := by
  have h1 := sq_nonneg_int (w1 - w2)
  have h2 := sq_nonneg_int (w1 - w3)
  have h3 := sq_nonneg_int (w2 - w3)
  have eq := quad_m3_sos w1 w2 w3
  omega

/-- Universal sign-flip for m >= 4 (n = m + 2 >= 6): -m*(m - 3) < 0. -/
theorem lead_m_neg_for_all_ge_4 (m : Int) (hm : 4 <= m) :
    -(m * (m - 3)) < 0 := by
  have hpos : 0 < m * (m - 3) := Int.mul_pos (by omega) (by omega)
  omega

/-- Cleared-denominator 4x4 leading matrix for [L^6] det M^(3)(f_{m,L}):
    Multiplying rows 0, 1, 2 by 2 and row 3 by 4 clears all denominators in M_tilde(m),
    scaling the determinant by 2 * 2 * 2 * 4 = 32, so det(D * M_tilde(m)) = -16 * m * (m - 3). -/
def clearedLeadDet4 (m : Int) : Int :=
  det4
    (m * (m - 1) + 2 * m)                      (2 * (m + 1))               2                 2
    (m * (m - 1))                              (2 * m)                     2                 2
    (m * (m - 1) * (m - 2))                    (2 * m * (m - 1))           (2 * m)           (2 * (m + 1))
    (m * (m - 1) * (m - 2) * (m - 3))          (2 * m * (m - 1) * (m - 2)) (2 * m * (m - 1)) (2 * m * (m - 1) + 4 * m)

/-- Polynomial representation of clearedLeadDet4 in UPoly. -/
def clearedLeadPoly4 : UPoly :=
  let m := UPoly.var
  let m1 := UPoly.sub m (UPoly.const 1)
  let m2 := UPoly.sub m (UPoly.const 2)
  let m3 := UPoly.sub m (UPoly.const 3)
  let mp1 := UPoly.add m (UPoly.const 1)
  let mm1 := UPoly.mul m m1
  let mm12 := UPoly.mul mm1 m2
  let mm123 := UPoly.mul mm12 m3
  UPoly.pdet4
    (UPoly.add mm1 (UPoly.scale 2 m))     (UPoly.scale 2 mp1)    (UPoly.const 2)      (UPoly.const 2)
    mm1                                   (UPoly.scale 2 m)      (UPoly.const 2)      (UPoly.const 2)
    mm12                                  (UPoly.scale 2 mm1)    (UPoly.scale 2 m)    (UPoly.scale 2 mp1)
    mm123                                 (UPoly.scale 2 mm12)   (UPoly.scale 2 mm1)  (UPoly.add (UPoly.scale 2 mm1) (UPoly.scale 4 m))

theorem clearedLeadPoly4_trim :
    UPoly.trim clearedLeadPoly4 = [0, 48, -16] := by
  rfl

/-- Exact polynomial identity det(D * M_tilde(m)) = -16 * m * (m - 3) for ALL m : Int,
    proved constructively via UPoly reflection (zero Classical.choice!). -/
theorem clearedLeadDet4_eq (m : Int) :
    clearedLeadDet4 m = -16 * (m * (m - 3)) := by
  have heval : UPoly.eval clearedLeadPoly4 m = clearedLeadDet4 m := by
    unfold clearedLeadPoly4 clearedLeadDet4
    simp only [eval_pdet4, UPoly.eval_add, UPoly.eval_sub, UPoly.eval_mul, UPoly.eval_scale,
               UPoly.var, UPoly.const, UPoly.eval, Int.mul_zero, Int.add_zero, Int.zero_add,
               Int.mul_one, Int.mul_assoc]
  have htrim : UPoly.eval clearedLeadPoly4 m = UPoly.eval [0, 48, -16] m := by
    rw [← UPoly.eval_trim, clearedLeadPoly4_trim]
  rw [← heval, htrim]
  simp only [UPoly.eval, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_add, Int.mul_sub]
  have hm3 : m * (m * -16) = -16 * (m * m) := by
    rw [Int.mul_comm m (-16), ← Int.mul_assoc, Int.mul_comm m (-16), Int.mul_assoc]
  have hm4 : -16 * (m * 3) = -(48 * m) := by
    rw [Int.mul_comm m 3, ← Int.mul_assoc]
    have hc : (-16 : Int) * 3 = -48 := by decide
    rw [hc]; omega
  rw [hm3, hm4]
  have hm5 : m * 48 = 48 * m := Int.mul_comm m 48
  rw [hm5]
  omega

theorem clearedLeadDet4_neg_for_all_ge_4 (m : Int) (hm : 4 <= m) :
    clearedLeadDet4 m < 0 := by
  rw [clearedLeadDet4_eq]
  have h := lead_m_neg_for_all_ge_4 m hm
  have hmul : -16 * (m * (m - 3)) = 16 * (-(m * (m - 3))) := by
    rw [Int.mul_neg, Int.neg_mul]
  rw [hmul]
  omega

/-- Universal 2-orbit identity for det M^(2) at n = 2 (proved constructively, zero Classical.choice). -/
def detM2_n2 (u1 u2 v1 v2 : Int) : Int :=
  det3 (v1 * v2) (v1 + v2) 1
       (u1 * v2 + u2 * v1) (u1 * v2 + u2 * v1) (u1 + u2)
       0 0 (u1 * u2)

/-- Actual M^(2) at n = 2 has a_{1,2} = 0, a_{2,1} = 0, a_{2,2} = 0, a_{1,1} = u1*v2 + u2*v1,
    a_{0,2} = v1*v2, a_{0,1} = v1+v2, a_{0,0} = 1, a_{1,0} = u1+u2, a_{2,0} = u1*u2. -/
def detM2_n2_exact (u1 u2 v1 v2 : Int) : Int :=
  det3 (v1 * v2) (v1 + v2) 1
       0 (u1 * v2 + u2 * v1) (u1 + u2)
       0 0 (u1 * u2)

theorem detM2_n2_exact_identity (u1 u2 v1 v2 : Int) :
    detM2_n2_exact u1 u2 v1 v2 = u1 * v1 * u2 * v2 * (u1 * v2 + u2 * v1) := by
  unfold detM2_n2_exact det3 det2
  simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
  have h1 : v1 * v2 * ((u1 * v2 + u2 * v1) * (u1 * u2)) =
      u1 * v1 * u2 * v2 * (u1 * v2 + u2 * v1) := by
    rw [Int.mul_comm (u1 * v2 + u2 * v1) (u1 * u2), ← Int.mul_assoc]
    congr 1
    rw [Int.mul_assoc v1 v2 (u1 * u2), Int.mul_left_comm v2 u1 u2,
        ← Int.mul_assoc v1 u1 (v2 * u2), Int.mul_comm v1 u1,
        Int.mul_comm v2 u2, ← Int.mul_assoc]
  exact h1

theorem detM2_n2_exact_pos (u1 u2 v1 v2 : Int)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hv1 : 0 < v1) (hv2 : 0 < v2) :
    0 < detM2_n2_exact u1 u2 v1 v2 := by
  rw [detM2_n2_exact_identity]
  have h1 : 0 < u1 * v1 := Int.mul_pos hu1 hv1
  have h2 : 0 < u1 * v1 * u2 := Int.mul_pos h1 hu2
  have h3 : 0 < u1 * v1 * u2 * v2 := Int.mul_pos h2 hv2
  have h4 : 0 < u1 * v2 + u2 * v1 := Int.add_pos (Int.mul_pos hu1 hv2) (Int.mul_pos hu2 hv1)
  exact Int.mul_pos h3 h4

/-! ## Section 2: Concrete Exact Determinant Witnesses for Question 11 -/

/-- Exact integer witness for Question 11 at (n = 6, d = 3, L = 30):
    f_{4,30}(x, y) = (1 + x + y)^4 (1 + 30x + y)(1 + x + 30y). -/
theorem witness_q11_n6_d3 :
    det4
      310   160   35   1
      6266  4294  1161 35
      11602 11922 4294 160
      5646  11602 6266 310
    = -43814184 := by
  decide

theorem witness_q11_n6_d3_neg :
    det4
      310   160   35   1
      6266  4294  1161 35
      11602 11922 4294 160
      5646  11602 6266 310
    < 0 := by
  rw [witness_q11_n6_d3]; decide

/-- Exact integer witness for Question 11 shifted univariate subclass (b_k = 1):
    f(x, y) = (x + y)^4 (x + y + 1)^3 at d = 5 gives det M^(5) = -1044 < 0. -/
theorem witness_q11_shifted_d5 :
    det6
      3   1   0   0   0   0
      18  15  4   0   0   0
      21  45  30  6   0   0
      0   35  60  30  4   0
      0   0   35  45  15  1
      0   0   0   21  18  3
    = -1044 := by
  decide

theorem witness_q11_shifted_d5_neg :
    det6
      3   1   0   0   0   0
      18  15  4   0   0   0
      21  45  30  6   0   0
      0   35  60  30  4   0
      0   0   35  45  15  1
      0   0   0   21  18  3
    < 0 := by
  rw [witness_q11_shifted_d5]; decide

/-- Exact integer witness for Question 11 at (n = 5, d = 4, L = 134):
    u = (5, 1, 1, 134, 268), v = (1, 3, 402, 1, 1) gives det M^(4) = -10738698529659472309483296 < 0. -/
theorem witness_q11_n5_d4 :
    det5
      4023   4834     2424      408      1
      491247 1147736  822140    166060   409
      0      45898768 61422829  15562798 38737
      0      0        231908177 88156868 255811
      0      0        0         72759722 397042
    = -10738698529659472309483296 := by
  decide

theorem witness_q11_n5_d4_neg :
    det5
      4023   4834     2424      408      1
      491247 1147736  822140    166060   409
      0      45898768 61422829  15562798 38737
      0      0        231908177 88156868 255811
      0      0        0         72759722 397042
    < 0 := by
  rw [witness_q11_n5_d4]; decide

/-! ## Section 3: Exact Certificates for Question 6 (All d >= 2) -/

/-- Positive definiteness of A_0 = I + w1*w1^T + 8*w2*w2^T with w1 = (2,-1,-1), w2 = (0,1,1):
    x^T A_0 x = x1^2 + x2^2 + x3^2 + (2*x1 - x2 - x3)^2 + 8*(x2 + x3)^2 > 0 for x != 0. -/
theorem q6_A0_quadratic_form (x1 x2 x3 : Int) :
    5 * (x1 * x1) + 10 * (x2 * x2) + 10 * (x3 * x3) - 4 * (x1 * x2) - 4 * (x1 * x3) + 18 * (x2 * x3) =
      x1 * x1 + x2 * x2 + x3 * x3 +
      (2 * x1 - x2 - x3) * (2 * x1 - x2 - x3) +
      8 * ((x2 + x3) * (x2 + x3)) := by
  have h1 : (2 * x1) * (2 * x1) = 4 * (x1 * x1) := mul_coeff2 2 2 x1 x1
  have h2 : (2 * x1) * x2 = 2 * (x1 * x2) := Int.mul_assoc 2 x1 x2
  have h3 : x2 * (2 * x1) = 2 * (x1 * x2) := by rw [Int.mul_comm x2 (2 * x1), h2]
  have h4 : (2 * x1) * x3 = 2 * (x1 * x3) := Int.mul_assoc 2 x1 x3
  have h5 : x3 * (2 * x1) = 2 * (x1 * x3) := by rw [Int.mul_comm x3 (2 * x1), h4]
  have h6 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, h1, h2, h3, h4, h5, h6]
  omega

theorem q6_A0_pos_def (x1 x2 x3 : Int) (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0) :
    0 < 5 * (x1 * x1) + 10 * (x2 * x2) + 10 * (x3 * x3) - 4 * (x1 * x2) - 4 * (x1 * x3) + 18 * (x2 * x3) := by
  rw [q6_A0_quadratic_form]
  have s1 := sq_nonneg_int x1
  have s2 := sq_nonneg_int x2
  have s3 := sq_nonneg_int x3
  have s4 := sq_nonneg_int (2 * x1 - x2 - x3)
  have s5 := sq_nonneg_int (x2 + x3)
  rcases hne with h1 | h2 | h3
  · have p := sq_pos_of_ne_zero x1 h1; omega
  · have p := sq_pos_of_ne_zero x2 h2; omega
  · have p := sq_pos_of_ne_zero x3 h3; omega

/-- Positive semidefiniteness of rank-2 B_0 = v1*v1^T + v2*v2^T with v1 = (3,-3,-1), v2 = (1,0,-1). -/
theorem q6_B0_quadratic_form (x1 x2 x3 : Int) :
    10 * (x1 * x1) + 9 * (x2 * x2) + 2 * (x3 * x3) - 18 * (x1 * x2) - 8 * (x1 * x3) + 6 * (x2 * x3) =
      (3 * x1 - 3 * x2 - x3) * (3 * x1 - 3 * x2 - x3) + (x1 - x3) * (x1 - x3) := by
  have h1 : (3 * x1) * (3 * x1) = 9 * (x1 * x1) := mul_coeff2 3 3 x1 x1
  have h2 : (3 * x2) * (3 * x2) = 9 * (x2 * x2) := mul_coeff2 3 3 x2 x2
  have h3 : (3 * x1) * (3 * x2) = 9 * (x1 * x2) := mul_coeff2 3 3 x1 x2
  have h4 : (3 * x2) * (3 * x1) = 9 * (x1 * x2) := by rw [Int.mul_comm (3 * x2) (3 * x1), h3]
  have h5 : (3 * x1) * x3 = 3 * (x1 * x3) := Int.mul_assoc 3 x1 x3
  have h6 : x3 * (3 * x1) = 3 * (x1 * x3) := by rw [Int.mul_comm x3 (3 * x1), h5]
  have h7 : (3 * x2) * x3 = 3 * (x2 * x3) := Int.mul_assoc 3 x2 x3
  have h8 : x3 * (3 * x2) = 3 * (x2 * x3) := by rw [Int.mul_comm x3 (3 * x2), h7]
  have h9 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
  simp only [Int.mul_sub, Int.sub_mul, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  omega

theorem q6_B0_pos_semidef (x1 x2 x3 : Int) :
    0 <= 10 * (x1 * x1) + 9 * (x2 * x2) + 2 * (x3 * x3) - 18 * (x1 * x2) - 8 * (x1 * x3) + 6 * (x2 * x3) := by
  rw [q6_B0_quadratic_form]
  have s1 := sq_nonneg_int (3 * x1 - 3 * x2 - x3)
  have s2 := sq_nonneg_int (x1 - x3)
  omega

/-- Exact F_2(f_0)(x) = 17481 - 7721598 x and opposite signs c_0 * c_1 < 0. -/
theorem q6_f0_F2_coeffs :
    det3 1 21 22 25 259 223 111 398 0 = 17481 ∧
    det3 25 259 223 111 398 0 87 0 0 = -7721598 := by
  decide

/-- Exact F_2 of Fisk's Remark 10 polynomial: 1760 - 7936 x (positive root 55/248). -/
theorem q6_fisk_remark10_F2_coeffs :
    det3 1 30 22 24 164 64 16 62 0 = 1760 ∧
    det3 24 164 64 16 62 0 2 0 0 = -7936 := by
  decide

/-! ## Section 4: Exact Certificates for Question 7 (Sharp Minimal Degrees) -/

/-- Universal positive definiteness of the 2x2 minimal degree-2 triple:
    A = diag(8, 1), B = [[5, 2], [2, 1]], C = [[5, -2], [-2, 1]]. -/
theorem q7_deg2_A_pos_def (x1 x2 : Int) (hne : x1 ≠ 0 ∨ x2 ≠ 0) :
    0 < 8 * (x1 * x1) + x2 * x2 := by
  have s1 := sq_nonneg_int x1
  have s2 := sq_nonneg_int x2
  rcases hne with h1 | h2
  · have p := sq_pos_of_ne_zero x1 h1; omega
  · have p := sq_pos_of_ne_zero x2 h2; omega

theorem q7_deg2_B_pos_def (x1 x2 : Int) (hne : x1 ≠ 0 ∨ x2 ≠ 0) :
    0 < 5 * (x1 * x1) + 4 * (x1 * x2) + x2 * x2 := by
  have c1 : (2 * x1) * (2 * x1) = 4 * (x1 * x1) := mul_coeff2 2 2 x1 x1
  have c2 : (2 * x1) * x2 = 2 * (x1 * x2) := Int.mul_assoc 2 x1 x2
  have c3 : x2 * (2 * x1) = 2 * (x1 * x2) := by rw [Int.mul_comm x2 (2 * x1), c2]
  have eq : 5 * (x1 * x1) + 4 * (x1 * x2) + x2 * x2 =
      x1 * x1 + (2 * x1 + x2) * (2 * x1 + x2) := by
    simp only [Int.mul_add, Int.add_mul, c1, c2, c3]; omega
  rw [eq]
  have s1 := sq_nonneg_int x1
  have s2 := sq_nonneg_int (2 * x1 + x2)
  rcases hne with h1 | h2
  · have p := sq_pos_of_ne_zero x1 h1; omega
  · by_cases hx : x1 = 0
    · subst hx
      have p := sq_pos_of_ne_zero x2 h2
      simp only [Int.mul_zero, Int.zero_add]
      exact p
    · have p := sq_pos_of_ne_zero x1 hx; omega

theorem q7_deg2_C_pos_def (x1 x2 : Int) (hne : x1 ≠ 0 ∨ x2 ≠ 0) :
    0 < 5 * (x1 * x1) - 4 * (x1 * x2) + x2 * x2 := by
  have c1 : (2 * x1) * (2 * x1) = 4 * (x1 * x1) := mul_coeff2 2 2 x1 x1
  have c2 : (2 * x1) * x2 = 2 * (x1 * x2) := Int.mul_assoc 2 x1 x2
  have c3 : x2 * (2 * x1) = 2 * (x1 * x2) := by rw [Int.mul_comm x2 (2 * x1), c2]
  have eq : 5 * (x1 * x1) - 4 * (x1 * x2) + x2 * x2 =
      x1 * x1 + (2 * x1 - x2) * (2 * x1 - x2) := by
    simp only [Int.mul_sub, Int.sub_mul, c1, c2, c3]; omega
  rw [eq]
  have s1 := sq_nonneg_int x1
  have s2 := sq_nonneg_int (2 * x1 - x2)
  rcases hne with h1 | h2
  · have p := sq_pos_of_ne_zero x1 h1; omega
  · by_cases hx : x1 = 0
    · subst hx
      have p := sq_pos_of_ne_zero (-x2) (by omega)
      have hneg : 0 - x2 = -x2 := by omega
      simp only [Int.mul_zero]
      rw [hneg]; omega
    · have p := sq_pos_of_ne_zero x1 hx; omega

/-- Exact Q7 deg-2 polynomial coefficients: F_2(x, y, z) = -25 x^2 + 6 x - 18(1 + y + z). -/
theorem q7_deg2_F2_formula (x y z : Int) :
    ((8 * (x * x) + 9 * x + 1) * 18 - (13 * x + 6) * (13 * x + 6)) +
    ((13 * x + 6) * 0 - 1 * 18) * y +
    ((13 * x + 6) * 0 - 18 * 1) * z =
      -25 * (x * x) + 6 * x - 18 - 18 * y - 18 * z := by
  have h1 : 8 * (x * x) * 18 = 144 * (x * x) := by
    rw [Int.mul_comm (8 * (x * x)) 18, ← Int.mul_assoc]
    have hc : (18 : Int) * 8 = 144 := by decide
    rw [hc]
  have h2 : (13 * x) * (13 * x) = 169 * (x * x) := mul_coeff2 13 13 x x
  have h3 : 9 * x * 18 = 162 * x := by
    rw [Int.mul_comm (9 * x) 18, ← Int.mul_assoc]
    have hc : (18 : Int) * 9 = 162 := by decide
    rw [hc]
  have h4 : 13 * x * 6 = 78 * x := by
    rw [Int.mul_comm (13 * x) 6, ← Int.mul_assoc]
    have hc : (6 : Int) * 13 = 78 := by decide
    rw [hc]
  have h5 : 6 * (13 * x) = 78 * x := by rw [Int.mul_comm 6 (13 * x), h4]
  simp only [Int.mul_add, Int.add_mul, Int.mul_zero, Int.zero_sub, Int.mul_one, Int.one_mul,
             Int.neg_mul, h1, h2, h3, h4, h5]
  omega

/-- Universal positive definiteness of any 3x3 rank-1 perturbation of the identity I_3 + v*v^T. -/
theorem rank1_identity_pos_def (v1 v2 v3 x1 x2 x3 : Int)
    (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0) :
    0 < x1 * x1 + x2 * x2 + x3 * x3 + (v1 * x1 + v2 * x2 + v3 * x3) * (v1 * x1 + v2 * x2 + v3 * x3) := by
  have s1 := sq_nonneg_int x1
  have s2 := sq_nonneg_int x2
  have s3 := sq_nonneg_int x3
  have s4 := sq_nonneg_int (v1 * x1 + v2 * x2 + v3 * x3)
  rcases hne with h1 | h2 | h3
  · have p := sq_pos_of_ne_zero x1 h1; omega
  · have p := sq_pos_of_ne_zero x2 h2; omega
  · have p := sq_pos_of_ne_zero x3 h3; omega

/-- Exact Routh-Hurwitz H_3 determinant < 0 for Q7 deg-3 3x3 PD witness:
    -F_2(x, 1, 1) = 8498 x^4 + 16876 x^3 + 75082 x^2 + 36570 x + 131352. -/
theorem q7_deg3_hurwitz_H3_neg :
    det3
      16876 36570 0
      8498  75082 131352
      0     16876 36570
    = -2436638820312 ∧
    det3
      16876 36570 0
      8498  75082 131352
      0     16876 36570
    < 0 := by
  decide

/-- Exact Routh-Hurwitz H_3 determinant < 0 for Q7 n=4 positive linear product witness. -/
theorem q7_lin4_hurwitz_H3_neg :
    det3
      1424808000000    3492191221200    674062968612
      20110200000000   55807705140000   32786386821804
      0                1424808000000    3492191221200
    = -14814287859920656689885600000000000000 ∧
    det3
      1424808000000    3492191221200    674062968612
      20110200000000   55807705140000   32786386821804
      0                1424808000000    3492191221200
    < 0 := by
  decide

end FiskMultivariate
