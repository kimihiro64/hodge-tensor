/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ErrorOrder

/-!
# The sharp uniform test for conservative prices

An approximation log ratio can have either sign. The other two inputs
are excess costs after clipping. Normalizing by the positive remaining
mass removes the signed term from the comparison of two budgets.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {c d : Fin 3 -> Real}

/-- Cost in addition to the mandatory log price. -/
def errorDebt (c : Fin 3 -> Real) (l g : Real) : Real :=
  c 1 * l + c 2 * g + errorEntropy c

/-- Signed profit using the log approximation ratio and two excesses. -/
def budgetGain (c : Fin 3 -> Real) (z l g : Real) : Real :=
  -(c 0 * z + errorDebt c l g)

/-- Cross-multiplied comparison including the signed term. -/
theorem budgetGain_scale (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d)
    (z : Real) {l g : Real} (hl : 0 <= l) (hg : 0 <= g) :
    c 0 * budgetGain d z l g <= d 0 * budgetGain c z l g := by
  unfold budgetGain errorDebt
  have left := mul_le_mul_of_nonneg_right (h 1) hl
  have right := mul_le_mul_of_nonneg_right (h 2) hg
  linarith only [left, right, entropy_scale hc hd h]

/-- A gain transfers from the more expensive budget. -/
theorem budgetGain_pos (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d)
    {z l g : Real} (hl : 0 <= l) (hg : 0 <= g) (m : 0 < budgetGain d z l g) :
    0 < budgetGain c z l g :=
  pos_of_mul_pos_right ((mul_pos hc.2 m).trans_le (budgetGain_scale hc hd h z hl hg)) hd.2.le

private theorem slope_le {u v s t : Real}
    (h : forall x : Real, 0 <= x -> u * x + s <= v * x + t) : u <= v := by
  apply le_of_not_gt
  intro high
  have gap := sub_pos.mpr high
  let x := (t - s + 1) / (u - v)
  have low : 0 <= x := div_nonneg (by linarith [h 0 le_rfl]) gap.le
  have e : x * (u - v) = t - s + 1 :=
    div_mul_cancel_of_imp (fun a => (gap.ne' a).elim)
  linarith only [e, h x low]

/-- The exact uniform transfer criterion over arbitrary real approximation
prices and nonnegative excesses. A price vector at the zero threshold of
the first budget detects any reversal of the normalized coefficients. -/
theorem gain_transfer_iff (hc : ValidBudget c) (hd : ValidBudget d) :
    (forall z l g, 0 <= l -> 0 <= g ->
      0 < budgetGain d z l g -> 0 < budgetGain c z l g) <-> ErrorOrder c d := by
  refine Iff.intro (fun all => ?_) (fun h _ _ _ hl hg => budgetGain_pos hc hd h hl hg)
  have bound (l g : Real) (hl : 0 <= l) (hg : 0 <= g) :
      d 0 * errorDebt c l g <= c 0 * errorDebt d l g := by
    let z := -errorDebt c l g / c 0
    have zero : z * c 0 = -errorDebt c l g :=
      div_mul_cancel_of_imp (fun a => (hc.2.ne' a).elim)
    have nd : budgetGain d z l g <= 0 := by
      apply le_of_not_gt
      intro gt
      have a := all z l g hl hg gt
      unfold budgetGain at a
      linarith only [zero, a]
    unfold budgetGain at nd
    linarith only [mul_le_mul_of_nonneg_left nd hc.2.le, congrArg (fun x => d 0 * x) zero]
  intro i
  have split : Or (i = 0) (Or (i = 1) (i = 2)) := by omega
  rcases split with eq | eq | eq
  next => rw [eq, mul_comm]
  next =>
    rw [eq]
    apply slope_le (s := d 0 * errorEntropy c) (t := c 0 * errorEntropy d)
    intro x hx
    simpa only [errorDebt, mul_zero, add_zero, mul_add, mul_assoc] using bound x 0 hx le_rfl
  next =>
    rw [eq]
    apply slope_le (s := d 0 * errorEntropy c) (t := c 0 * errorEntropy d)
    intro x hx
    simpa only [errorDebt, mul_zero, zero_add, mul_add, mul_assoc] using bound 0 x le_rfl hx

variable {K : Type*} [Fintype K] {J : Fin 3 -> Type*}
    [forall i, Fintype (J i)] (L : (i : Fin 3) -> J i -> K -> Real)

/-- Identify the actual signed margin of the placement. -/
theorem errorMargin_budget (c : Fin 3 -> Real) (a : K -> Real) :
    errorMargin L c a =
      budgetGain c (Real.log (expBill (L 0) a))
        (max 0 (Real.log (expBill (L 1) a))) (max 0 (Real.log (expBill (L 2) a))) := by
  unfold budgetGain errorDebt errorMargin
  ring

/-- Quantitative guarantee on every placement. -/
theorem errorMargin_scale (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d)
    (a : K -> Real) : c 0 * errorMargin L d a <= d 0 * errorMargin L c a := by
  rw [errorMargin_budget, errorMargin_budget]
  exact budgetGain_scale hc hd h _ (le_max_left _ _) (le_max_left _ _)

/-- A conservative win needs no change of placement. -/
theorem errorMargin_transfer (hc : ValidBudget c) (hd : ValidBudget d) (h : ErrorOrder c d)
    {a : K -> Real} (m : 0 < errorMargin L d a) : 0 < errorMargin L c a :=
  pos_of_mul_pos_right ((mul_pos hc.2 m).trans_le (errorMargin_scale L hc hd h a)) hd.2.le

/-- For independent raw error caps the corner is exact for robustness
over the whole rectangle of admissible probability triples. -/
theorem robust_margin_iff (hd : ValidBudget d) (a : K -> Real) :
    0 < errorMargin L d a <->
      forall c, ValidBudget c -> c 1 <= d 1 -> c 2 <= d 2 -> 0 < errorMargin L c a :=
  Iff.intro (fun win _ hc hl hg =>
    errorMargin_transfer L hc hd (errorOrder_of_bounds hc hd hl hg) win)
    (fun h => h d hd le_rfl le_rfl)

/-- Any reversal in one of the two ratios can already fail with one
row per group and a single column in the real loss model. -/
theorem singleton_transfer_iff (hc : ValidBudget c) (hd : ValidBudget d) :
    (forall A : Fin 3 -> Unit -> Unit -> Real,
      0 < errorMargin (J := fun _ => Unit) A d (fun _ => 1) ->
      0 < errorMargin (J := fun _ => Unit) A c (fun _ => 1)) <-> ErrorOrder c d := by
  refine Iff.intro (fun test => (gain_transfer_iff hc hd).mp ?_)
    (fun h A => errorMargin_transfer (J := fun _ => Unit) A hc hd h)
  intro z l g hl hg win
  let A (i : Fin 3) (_ _ : Unit) := if i = 0 then z else if i = 1 then l else g
  have eq (b : Fin 3 -> Real) :
      errorMargin (J := fun _ => Unit) A b (fun _ => 1) = budgetGain b z l g := by
    rw [errorMargin_budget]
    simp [expBill, rowMix, A, max_eq_right hl, max_eq_right hg]
  rw [<- eq] at win
  rw [<- eq]
  exact test A win

end TensorGeometry.WeightedCut

end
