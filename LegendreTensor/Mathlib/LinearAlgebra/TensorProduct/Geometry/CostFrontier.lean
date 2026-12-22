/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.JointPrice

/-!
# A single comparison of both exchange costs

Use natural logs for the two overheads, and compare their exponentials
before making a numerical choice of padding. In the thin rectangle
regime the residual budget for the packed operation exceeds three bits.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

/-- Relative value of the target versus the two summands. -/
def jointCost (w P R : Real) : Prop :=
  Real.exp (4 * Real.log 2 / w) <= Real.exp (P/w) + Real.exp (R/w)

theorem paid_rank {M A u b : Nat} (hm : 0 < M)
    (cost : 39 * Real.log A <= (M : Real) * (Real.log u - Real.log b)) :
    rankBill M A u b <= 0 := by
  have p := (Nat.cast_pos.mpr hm : (0:Real) < M)
  apply le_of_mul_le_mul_left _ p
  unfold rankBill
  rw [mul_sub, <- mul_assoc, mul_comm (M:Real) (_ / _),
    div_mul_cancel_of_imp (fun t => (p.ne' t).elim)]
  linarith only [cost]

private theorem fourth_gap {w : Real} (hw : 0 < w) (cap : w <= 21/10) :
    Real.exp (3 * Real.log 2 / w) + 1 < Real.exp (4 * Real.log 2 / w) := by
  let x := Real.log 2 / w
  have small : Real.log (25/18) < x := by
    have h := Real.log_lt_log (by positivity : (0:Real) < (25/18)^21)
      (by norm_num : (25/18:Real)^21 < 2^10)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    have p := Real.log_pos (by norm_num : (1:Real) < 25/18)
    apply lt_of_mul_lt_mul_right _ hw.le
    unfold x
    rw [div_mul_cancel_of_imp (fun t => (hw.ne' t).elim)]
    linarith only [h, mul_le_mul_of_nonneg_left cap p.le]
  have big : 25/18 < Real.exp x := by
    simpa only [Real.exp_log (by norm_num : (0:Real) < 25/18)] using Real.exp_lt_exp.mpr small
  have prod : 1 < Real.exp x ^ 3 * (Real.exp x - 1) := by
    have cube : (25/18:Real)^3 <= Real.exp x ^ 3 := by
      rw [pow_succ, pow_succ (Real.exp x), sq, sq]
      exact mul_le_mul (mul_le_mul big.le big.le (by norm_num) (by positivity))
        big.le (by norm_num) (by positivity)
    exact lt_of_lt_of_le (by norm_num : (1:Real) < (25/18)^3 * (25/18-1))
      (mul_le_mul cube
        (by linarith only [big] : (25/18:Real)-1 <= Real.exp x - 1) (by norm_num) (by positivity))
  have e (n : Nat) : Real.exp ((n:Real) * Real.log 2 / w) = Real.exp x ^ n := by
    rw [mul_div_assoc, Real.exp_nat_mul]
  rw [show (3:Real) = ((3:Nat):Real) by norm_num,
    show (4:Real) = ((4:Nat):Real) by norm_num, e, e]
  linarith only [prod]

/-- At most one straight cost for the rank term leaves more than
three bits for the packed term at this same scale. -/
theorem jointCost.three_bits {w P R : Real} (hit : jointCost w P R)
    (hw : 0 < w) (cap : w <= 21/10) (paid : R <= 0) : 3 * Real.log 2 < P := by
  apply lt_of_not_ge
  intro low
  have upper := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right low hw.le)
  have rank := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg paid hw.le)
  exact (fourth_gap hw cap).not_ge (hit.trans (add_le_add upper rank))

private theorem remove_padding {M s : Nat} (hm : 0 < M)
    (bound : 3 * Real.log 2 < packedBill M 8 s) :
    14 * (M:Real) * Real.log 2 < 390 * Real.log ((9*s : Nat) : Real) := by
  have gap := Real.log_lt_log (by positivity : (0:Real) < (9/8)^5)
    (by norm_num : (9/8:Real)^5 < 2)
  rw [Real.log_pow, Nat.cast_ofNat] at gap
  have p := (Nat.cast_pos.mpr hm : (0:Real) < M)
  unfold packedBill at bound
  rw [show (8:Nat)+1=9 by decide, Nat.cast_ofNat, Nat.cast_ofNat] at bound
  have cost := mul_lt_mul_of_pos_left bound p
  rw [mul_add, <- mul_assoc (M:Real) (_ / _) _, mul_comm (M:Real) (_ / _),
    div_mul_cancel_of_imp (fun t => (p.ne' t).elim)] at cost
  linarith only [cost, mul_lt_mul_of_pos_left gap p]

private theorem clear_joint {t Q C D : Nat}
    (hc : 0 < C) (cells : C <= 2 * Q)
    (size : 21840 <= Q * t)
    (cost : 14 * ((Q*t : Nat) : Real) * Real.log 2 <
      390 * Real.log ((9*D^C : Nat) : Real)) :
    2^t < D^56 := by
  have pos : (0 : Real) < Q*t := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 21840) size)
  have two := Real.log_pos (by norm_num : (1:Real) < 2)
  rw [Nat.cast_mul] at cost
  have dp : 0 < D := by
    by_contra bad
    have nonpos := le_of_not_gt bad
    have zero : D = 0 := Nat.eq_zero_of_le_zero nonpos
    rw [zero, zero_pow hc.ne', mul_zero, Nat.cast_zero, Real.log_zero, mul_zero] at cost
    exact (mul_pos (mul_pos (by norm_num) pos) two).not_ge cost.le
  have logD : 0 <= Real.log D := Real.log_nonneg (by exact_mod_cast dp : (1:Real) <= D)
  have hi : Real.log 9 < 4 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0:Real) < 9)
      (by norm_num : (9:Real) < 2^4)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num)
    (by positivity), Real.log_pow] at cost
  have big : (21840:Real) <= Q*t := by exact_mod_cast size
  have count : (C : Real) <= 2 * Q := by exact_mod_cast cells
  have needed : (t : Real) * Real.log 2 < 56 * Real.log D := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg Q : (0:Real) <= Q)
    linarith only [hi, cost,
      mul_le_mul_of_nonneg_right big two.le, mul_le_mul_of_nonneg_right count logD]
  have real : (2:Real)^t < (D:Real)^56 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    exact needed
  exact_mod_cast real

/-- The extra nine slots are absorbed at the specified finite scale. -/
theorem joint_threshold {q t D : Nat} (hm : 21840 <= q^2 * t) (hq : 8 * t < q)
    (hit : 3 * Real.log 2 < packedBill (q^2*t) 8 (D^(8*t*q+q^2))) :
    2^t < D^56 := by
  have qp : 0 < q := by omega
  have cost := remove_padding (M := q^2*t) (by omega) hit
  refine clear_joint (Q := q^2) (C := 8*t*q+q^2) (by positivity) ?_ hm cost
  rw [two_mul]
  apply Nat.add_le_add_right
  rw [sq]
  exact Nat.mul_le_mul_right _ hq.le

end
end TensorGeometry.Classes
