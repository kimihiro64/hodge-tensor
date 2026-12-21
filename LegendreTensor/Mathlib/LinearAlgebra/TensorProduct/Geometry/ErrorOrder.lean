/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TwoErrorPrice

/-!
# Entropy comparison after normalizing by remaining mass

The approximation weight is the first coordinate. Ordering both
error weights relative to it also orders the normalized entropy.
The argument uses the log tangent only on positive coordinates and
allows a comparison budget to introduce a previously absent error.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {c d : Fin 3 -> Real}

/-- A probability budget with strictly positive approximation weight. -/
def ValidBudget (c : Fin 3 -> Real) : Prop :=
  And (NetworkWeights c) (0 < c 0)

/-- The two cost ratios for c are no larger than those for d.
The definition is cross multiplied. Its ratio interpretation uses
positive approximation weights. -/
def ErrorOrder (c d : Fin 3 -> Real) : Prop :=
  forall i, d 0 * c i <= c 0 * d i

/-- Raw upper bounds on each of the two errors suffice. -/
theorem errorOrder_of_bounds (hc : ValidBudget c) (hd : ValidBudget d)
    (hl : c 1 <= d 1) (hg : c 2 <= d 2) : ErrorOrder c d := by
  have h := hc.1.2
  have k := hd.1.2
  rw [Fin.sum_univ_three] at h k
  have h0 : d 0 <= c 0 := by linarith
  intro i
  have split : Or (i = 0) (Or (i = 1) (i = 2)) := by omega
  rcases split with eq | eq | eq
  next => rw [eq, mul_comm]
  next => rw [eq]; exact mul_le_mul h0 hl (hc.1.1 _) hc.2.le
  next => rw [eq]; exact mul_le_mul h0 hg (hc.1.1 _) hc.2.le

/-- The order cannot discard a positive input coordinate. -/
theorem ErrorOrder.support (h : ErrorOrder c d) (hc : ValidBudget c)
    (hd : ValidBudget d) (i : Fin 3) (hi : 0 < c i) : 0 < d i := by
  have e := (mul_pos hd.2 hi).trans_le (h i)
  exact pos_of_mul_pos_right e hc.2.le

/-- An ordered budget spends at least as much total mass on errors. -/
theorem ErrorOrder.remaining (h : ErrorOrder c d) (hc : ValidBudget c)
    (hd : ValidBudget d) : d 0 <= c 0 := by
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rwa [<- Finset.mul_sum, <- Finset.mul_sum, hc.1.2, hd.1.2, mul_one, mul_one] at e

private theorem cross_term {x y : Real} (hx : 0 <= x) (hy : 0 <= y)
    (supp : 0 < x -> 0 < y) :
    x * Real.log y - x * Real.log x <= y - x := by
  rcases eq_or_lt_of_le hx with h | h
  next => simpa [<- h] using hy
  next =>
    have e := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (supp h) h)) hx
    rw [Real.log_div (supp h).ne' h.ne', mul_sub, mul_sub, mul_one, mul_comm x (y / x),
      div_mul_cancel_of_imp (fun e => (h.ne' e).elim)] at e
    exact e

/-- The entropy is bounded above by the cross entropy. A zero comparison
coordinate only occurs at a zero input coordinate. -/
theorem entropy_cross (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d) :
    errorEntropy c <= -(Finset.univ.sum fun i => c i * Real.log (d i)) := by
  have e := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cross_term (hc.1.1 i) (hd.1.1 i) (h.support hc hd i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hc.1.2, hd.1.2, sub_self] at e
  exact neg_le_neg (sub_nonpos.mp e)

/-- Quantitative reserve from increasing either normalized error weight.
The zero-coordinate convention on the right is harmless by support. -/
theorem entropy_reserve (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d) :
    (Finset.univ.sum fun i => (c 0 * d i - d 0 * c i) * (-Real.log (d i))) <=
      c 0 * errorEntropy d - d 0 * errorEntropy c := by
  have b := mul_le_mul_of_nonneg_left (entropy_cross hc hd h) hd.2.le
  apply le_trans _ (sub_le_sub le_rfl b)
  simp only [errorEntropy, mul_neg, Finset.mul_sum, <- Finset.sum_neg_distrib,
    <- Finset.sum_sub_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The entropy per unit of remaining mass increases in the error order. -/
theorem entropy_scale (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d) :
    d 0 * errorEntropy c <= c 0 * errorEntropy d := by
  apply sub_nonneg.mp
  apply le_trans _ (entropy_reserve hc hd h)
  apply Finset.sum_nonneg
  intro i _
  have u : d i <= 1 :=
    (Finset.single_le_sum (fun j _ => hd.1.1 j) (Finset.mem_univ i)).trans hd.1.2.le
  exact mul_nonneg (sub_nonneg.mpr (h i)) (neg_nonneg.mpr (Real.log_nonpos (hd.1.1 i) u))

end TensorGeometry.WeightedCut

end
