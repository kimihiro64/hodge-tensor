/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FrobeniusRank
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankDivisor

/-!
# Two-error rank after a rational change of coordinates

The denominator of a right inverse is charged at the rank of the
surviving minor. The other denominator and the modulus are independent.
-/

set_option autoImplicit false

namespace Matrix
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem integral_product (A W : Matrix n n Real) {s : Real}
    (ha : forall i j, _root_.Exists fun z : Int => s * A i j = z)
    (hw : forall i j, _root_.Exists fun z : Int => W i j = z) (i j : n) :
    _root_.Exists fun z : Int => s * (A * W) i j = z := by
  refine _root_.Exists.intro (Finset.univ.sum fun k => (ha i k).choose * (hw k j).choose) ?_
  rw [mul_apply, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Int.cast_mul, <- (ha i k).choose_spec, <- (hw k j).choose_spec, mul_assoc]

omit [DecidableEq n] in
private theorem divisible_product (G W : Matrix n n Real) {s : Real}
    (hg : forall i j, _root_.Exists fun z : Int => G i j = s * z)
    (hw : forall i j, _root_.Exists fun z : Int => W i j = z) (i j : n) :
    _root_.Exists fun z : Int => (G * W) i j = s * z := by
  refine _root_.Exists.intro (Finset.univ.sum fun k => (hg i k).choose * (hw k j).choose) ?_
  rw [mul_apply, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Int.cast_mul, <- mul_assoc, <- (hw k j).choose_spec]
  exact congrArg (fun x : Real => x * W k j) (hg i k).choose_spec

/-- The error is measured after right multiplication by W. Only the
retained term A needs a rank bound. D clears W and d divides the entries
of G. There is no divisibility assumption between D, d and a. -/
theorem two_error_readout (T A G W : Matrix n n Real) {a d D R : Nat} {e : Real}
    (decode : T * W = 1) (ha : 0 < a) (hd : 0 < d) (hD : 0 < D)
    (den : forall i j, _root_.Exists fun z : Int => (a:Real) * A i j = z)
    (high : forall i j, _root_.Exists fun z : Int => G i j = (d:Real) * z)
    (clear : forall i j, _root_.Exists fun z : Int => (D:Real) * W i j = z)
    (hr : A.rank <= R) (he : 0 <= e)
    (err : ((T - (A + G)) * W).frobeniusSq <= e^2 * Fintype.card n) :
    _root_.Exists fun t : Nat =>
      t <= Fintype.card n /\ (1-e^2) * Fintype.card n <= (t:Real) /\
      (d:Real)^t * 2^(Fintype.card n - t) <=
        ((a:Real) * d)^R * (D:Real)^t * (1+e)^Fintype.card n := by
  let B := (A + G) * W
  rw [Matrix.sub_mul, decode] at err
  have est := B.exists_padded_minor he err
  refine _root_.Exists.intro B.rank (And.intro B.rank_le_card_width (And.intro est.1 ?_))
  refine _root_.Exists.elim est.2 (fun u hu => _root_.Exists.elim hu (fun v hv => ?_))
  let C := HSMul.hSMul (D:Real) W
  have hc : forall i j, _root_.Exists fun z : Int => C i j = z := clear
  have hA := integral_product A C den hc
  have hG := divisible_product G C high hc
  let P := (A * C).submatrix u v
  let Q := (G * C).submatrix u v
  have small : P.rank <= R :=
    ((A * C).rank_submatrix_le u v).trans ((A.rank_mul_le_left C).trans hr)
  have eq : P + Q = HSMul.hSMul (D:Real) (B.submatrix u v) := by
    change ((A * C) + (G * C)).submatrix u v = _
    rw [<- Matrix.add_mul, show C = HSMul.hSMul (D:Real) W from rfl, Matrix.mul_smul]
    rfl
  have deteq : (P + Q).det = (D:Real)^B.rank * (B.submatrix u v).det := by
    rw [eq, Matrix.det_smul, Fintype.card_fin]
  have pd : 0 < (D:Real)^B.rank := pow_pos (Nat.cast_pos.mpr hD) _
  have nz : Not ((P + Q).det = 0) := by
    rw [deteq]
    exact mul_ne_zero pd.ne' hv.1
  have low := modulus_pow_le_det P Q ha hd (fun i j => hA (u i) (v j))
    (fun i j => hG (u i) (v j)) small nz
  rw [Fintype.card_fin, deteq, abs_mul, abs_of_pos pd] at low
  calc
    _ <= ((a:Real) * d)^R * ((D:Real)^B.rank * abs (B.submatrix u v).det) *
        2^(Fintype.card n - B.rank) :=
      mul_le_mul_of_nonneg_right low (pow_pos (by norm_num : (0:Real) < 2) _).le
    _ = ((a:Real) * d)^R * (D:Real)^B.rank *
        (2^(Fintype.card n - B.rank) * abs (B.submatrix u v).det) := by ring
    _ <= _ := mul_le_mul_of_nonneg_left hv.2
      (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) pd.le)

end
end Matrix
