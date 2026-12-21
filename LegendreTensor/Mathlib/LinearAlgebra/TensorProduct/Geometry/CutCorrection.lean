/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedCut

/-!
# Exact correction for direct-sum cut prices

Each row contains the positive ranks of a family of summands at one cut.
If a common list of values matches the weighted log price of each summand,
adding ranks before taking the weighted price overestimates the price of
adding those values by exactly a weighted sum of relative entropies.
The matching hypothesis does not assert existence of a spectral point.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

variable {J T : Type*} [Fintype J]

/-- Relative entropy in natural units, used here only for positive probabilities. -/
def divergence (q p : J -> Real) : Real :=
  Finset.univ.sum fun j => q j * (Real.log (q j) - Real.log (p j))

private theorem term_gap {x y : Real} (hx : 0 < x) (hy : 0 < y) (hne : Not (x = y)) :
    0 < x * (Real.log x - Real.log y) - (x - y) := by
  have ne : Not (y / x = 1) := fun e => hne ((div_eq_one_iff_eq hx.ne').mp e).symm
  have h := mul_lt_mul_of_pos_right (Real.log_lt_sub_one_of_pos (div_pos hy hx) ne) hx
  have cancel : y / x * x = y := div_mul_cancel_of_imp (fun e => (hx.ne' e).elim)
  rw [Real.log_div hy.ne' hx.ne', sub_mul (y / x), cancel] at h
  linarith

/-- Gibbs' inequality together with its exact equality test. -/
theorem divergence_spec {q p : J -> Real} (hq : forall j, 0 < q j)
    (hp : forall j, 0 < p j) (sq : Finset.univ.sum q = 1) (sp : Finset.univ.sum p = 1) :
    And (0 <= divergence q p) (divergence q p = 0 <-> q = p) := by
  classical
  let D := fun j => q j * (Real.log (q j) - Real.log (p j)) - (q j - p j)
  have eq : divergence q p = Finset.univ.sum D := by
    unfold D divergence
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sq, sp, sub_self, sub_zero]
  have nn (j : J) (_ : Membership.mem (Finset.univ : Finset J) j) : 0 <= D j := by
    by_cases h : q j = p j
    case pos => simp [D, h]
    case neg => exact (term_gap (hq j) (hp j) h).le
  rw [eq]
  refine And.intro (Finset.sum_nonneg nn) ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg nn]
  constructor
  next =>
    intro h
    funext j
    by_contra ne
    exact (term_gap (hq j) (hp j) ne).ne' (h j (Finset.mem_univ j))
  next =>
    intro h j _
    simp [D, h]

/-- The proportions of a strictly positive vector. -/
def shares (v : J -> Real) (j : J) : Real := v j / Finset.univ.sum v

variable [Nonempty J]

private theorem total_pos {v : J -> Real} (h : forall j, 0 < v j) :
    0 < Finset.univ.sum v := Finset.sum_pos (fun j _ => h j) Finset.univ_nonempty

private theorem shares_pos {v : J -> Real} (h : forall j, 0 < v j) (j : J) :
    0 < shares v j := div_pos (h j) (total_pos h)

private theorem shares_sum {v : J -> Real} (h : forall j, 0 < v j) :
    Finset.univ.sum (shares v) = 1 := by
  unfold shares
  rw [<- Finset.sum_div, div_self (total_pos h).ne']

variable [Fintype T] {w : T -> Real} {r : T -> J -> Real} {v : J -> Real}

/-- Match every summand with the same cut weights and the same global scale. -/
def Matches (w : T -> Real) (r : T -> J -> Real) (v : J -> Real) : Prop :=
  forall j, (Finset.univ.sum fun t => w t * Real.log (r t j)) =
    Finset.univ.sum w * Real.log (v j)

/-- Extra price of summing ranks independently in each row. -/
def excess (w : T -> Real) (r : T -> J -> Real) (v : J -> Real) : Real :=
  (Finset.univ.sum fun t => w t * Real.log (Finset.univ.sum (r t))) -
    Finset.univ.sum w * Real.log (Finset.univ.sum v)

/-- Signed mismatch on one summand, with the same scale as the total. -/
def discrepancy (w : T -> Real) (r : T -> J -> Real) (v : J -> Real) (j : J) : Real :=
  (Finset.univ.sum fun t => w t * Real.log (r t j)) -
    Finset.univ.sum w * Real.log (v j)

/-- Exact decomposition for arbitrary positive proposed values. Retain
the signed price mismatches before interpreting the divergence as savings. -/
theorem correction_signed (hr : forall t j, 0 < r t j) (hv : forall j, 0 < v j) :
    excess w r v - (Finset.univ.sum fun j => shares v j * discrepancy w r v j) =
      Finset.univ.sum fun t => w t * divergence (shares v) (shares (r t)) := by
  have per (j : J) :
      (Finset.univ.sum fun t => w t *
        (Real.log (shares v j) - Real.log (shares (r t) j))) =
        excess w r v - discrepancy w r v j := by
    have step (t : T) : Real.log (shares (r t) j) =
        Real.log (r t j) - Real.log (Finset.univ.sum (r t)) :=
      Real.log_div (hr t j).ne' (total_pos (hr t)).ne'
    have common : Real.log (shares v j) =
        Real.log (v j) - Real.log (Finset.univ.sum v) :=
      Real.log_div (hv j).ne' (total_pos hv).ne'
    simp only [step, common, mul_sub, Finset.sum_sub_distrib, excess, discrepancy]
    rw [<- Finset.sum_mul, <- Finset.sum_mul]
    ring
  unfold divergence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    lhs
    rw [<- one_mul (excess w r v), <- shares_sum hv, Finset.sum_mul]
  rw [<- Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [<- mul_sub, <- per j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- The exact gap is the average relative entropy in the direction
from the common value shares to each cut's rank shares, times total mass. -/
theorem Matches.correction (h : Matches w r v) (hr : forall t j, 0 < r t j)
    (hv : forall j, 0 < v j) :
    excess w r v = Finset.univ.sum fun t =>
      w t * divergence (shares v) (shares (r t)) := by
  have zero (j : J) : discrepancy w r v j = 0 := sub_eq_zero.mpr (h j)
  simpa only [zero, mul_zero, Finset.sum_const_zero, sub_zero] using
    correction_signed (w := w) hr hv

/-- Zero-weight rows impose no constraints. The correction vanishes
exactly when all active rows have the same proportions as the common values. -/
theorem Matches.excess_spec (h : Matches w r v) (hw : forall t, 0 <= w t)
    (hr : forall t j, 0 < r t j) (hv : forall j, 0 < v j) :
    And (0 <= excess w r v)
      (excess w r v = 0 <-> forall t, 0 < w t -> shares v = shares (r t)) := by
  have spec (t : T) := divergence_spec (shares_pos hv) (shares_pos (hr t))
    (shares_sum hv) (shares_sum (hr t))
  have nn (t : T) (_ : Membership.mem (Finset.univ : Finset T) t) :
      0 <= w t * divergence (shares v) (shares (r t)) :=
    mul_nonneg (hw t) (spec t).1
  rw [h.correction hr hv]
  refine And.intro (Finset.sum_nonneg nn) ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg nn]
  constructor
  next =>
    intro all t ht
    exact (spec t).2.mp ((mul_eq_zero.mp (all t (Finset.mem_univ t))).resolve_left ht.ne')
  next =>
    intro all t _
    rcases eq_or_lt_of_le (hw t) with ht | ht
    next => rw [<- ht, zero_mul]
    next => rw [(spec t).2.mpr (all t ht), mul_zero]

universe u

variable {S : Type*} [Fintype S] {c : T -> S -> Prop} {X Y : S -> Type u}
variable [forall s, Fintype (X s)] [forall s, Fintype (Y s)]

open Classical in
/-- Both summand ranks at a cut. -/
def rankRow (c : T -> S -> Prop) (A : Tensor Real X) (B : Tensor Real Y)
    (t : T) (i : Bool) : Real :=
  if i then (flatten (c t) A).rank else (flatten (c t) B).rank

open Classical in
/-- For two actual tensors, matching their separate weighted prices
fixes the correction on their direct sum. This is conditional on the
matches and positivity, without assuming any extension to other tensors. -/
theorem direct_correction (hc : Proper c) (A : Tensor Real X) (B : Tensor Real Y)
    (hr : forall t i, 0 < rankRow c A B t i) (u : Bool -> Real) (hu : forall i, 0 < u i)
    (ha : price c w A = Finset.univ.sum w * Real.log (u true))
    (hb : price c w B = Finset.univ.sum w * Real.log (u false)) :
    price c w (direct A B) - Finset.univ.sum w * Real.log (u true + u false) =
      Finset.univ.sum fun t => w t * divergence (shares u) (shares (rankRow c A B t)) := by
  classical
  have matchRows : Matches w (rankRow c A B) u := by
    intro i
    cases i
    case false => exact hb
    case true => exact ha
  rw [<- matchRows.correction hr hu, direct_price c w hc]
  simp [excess, rankRow]

end WeightedCut

end TensorGeometry

end
