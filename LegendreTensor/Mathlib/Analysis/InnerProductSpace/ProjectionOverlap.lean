/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
# Overlap of near-maximal projections

A winner contributes the maximum once. Every extra contribution
is bounded by a sum of absolute-value differences over distinct
pairs. The parallelogram law gives an explicit inverse-scale bound
on the corresponding sum of norm differences.
-/

set_option autoImplicit false

noncomputable section

namespace ProjectionOverlap

/-- The part of the absolute value of x left after trimming by |a|.
    The formula involves only absolute first moments. -/
def remainder (x a : Real) : Real := (abs (x+a) + abs (x-a))/2 - abs a

theorem remainder_eq (x a : Real) :
    remainder x a = max 0 (abs x - abs a) := by
  unfold remainder
  rcases le_total (abs x) (abs a) with h | h
  case inl =>
    rw [max_eq_left (by linarith : abs x - abs a <= 0)]
    rcases le_total 0 a with ha | ha
    case inl =>
      rw [abs_of_nonneg ha] at h
      rw [abs_of_nonneg ha, abs_of_nonneg (by linarith [neg_le_abs x] : 0 <= x+a),
        abs_of_nonpos (by linarith [le_abs_self x] : x-a <= 0)]
      ring
    case inr =>
      rw [abs_of_nonpos ha] at h
      rw [abs_of_nonpos ha, abs_of_nonpos (by linarith [le_abs_self x] : x+a <= 0),
        abs_of_nonneg (by linarith [neg_le_abs x] : 0 <= x-a)]
      ring
  case inr =>
    rw [max_eq_right (by linarith : 0 <= abs x - abs a)]
    rcases le_total 0 x with hx | hx
    case inl =>
      rw [abs_of_nonneg hx] at h
      rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [neg_le_abs a] : 0 <= x+a),
        abs_of_nonneg (by linarith [le_abs_self a] : 0 <= x-a)]
      ring
    case inr =>
      rw [abs_of_nonpos hx] at h
      rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [le_abs_self a] : x+a <= 0),
        abs_of_nonpos (by linarith [neg_le_abs a] : x-a <= 0)]
      ring

theorem remainder_nonneg (x a : Real) : 0 <= remainder x a :=
  (le_max_left _ _).trans_eq (remainder_eq x a).symm

/-- The maximum is paid once. The remaining terms are controlled by
    pairs of distinct indices, even when there are ties or all scores
    are negative. No maximizer is needed in the statement of the bound. -/
theorem overlap {I : Type*} [DecidableEq I] (s : Finset I) (b : I -> Real)
    {m r : Real} (hr : 0 <= r) (upper : forall i, Membership.mem s i -> b i <= m)
    (attained : Exists fun i => Membership.mem s i /\ b i = m) :
    max 0 m <= (s.sum fun i => max 0 (b i - r*(m-b i))) /\
    (s.sum fun i => max 0 (b i - r*(m-b i))) <= max 0 m +
      s.sum fun i => (s.erase i).sum fun j => remainder (b i) (r*(b j - b i)) := by
  let k := attained.choose
  have hk : Membership.mem s k := attained.choose_spec.1
  have top : b k = m := attained.choose_spec.2
  let f := fun i => max 0 (b i - r*(m-b i))
  let g := fun i => (s.erase i).sum fun j => remainder (b i) (r*(b j - b i))
  have gn (i : I) : 0 <= g i := Finset.sum_nonneg fun _ _ => remainder_nonneg _ _
  have same : f k = max 0 m := by simp [f, top]
  have rest : (s.erase k).sum f <= (s.erase k).sum g := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_erase.mp hi
    have mem := Finset.mem_erase.mpr (And.intro (Ne.symm h.1) hk)
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => remainder_nonneg (b i) (r*(b j-b i))) mem)
    rw [remainder_eq, top, abs_of_nonneg (mul_nonneg hr (sub_nonneg.mpr (upper i h.2)))]
    exact max_le_max le_rfl (by linarith only [le_abs_self (b i)])
  change max 0 m <= s.sum f /\ s.sum f <= max 0 m + s.sum g
  rw [<- Finset.add_sum_erase s f hk, <- Finset.add_sum_erase s g hk, same]
  exact And.intro (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _))
    (add_le_add le_rfl (rest.trans (le_add_of_nonneg_left (gn k))))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]

/-- The expected remainder under any linear projection law whose
    normalized absolute first moments are twice the norm. -/
def pairExcess (r : Real) (v u : E) : Real :=
  Norm.norm (v + HSMul.hSMul r (u-v)) + Norm.norm (v - HSMul.hSMul r (u-v)) -
    2 * Norm.norm (HSMul.hSMul r (u-v))

/-- Parallelogram estimate for the excess. No bound on the angle or
    ratio of the lengths is required. -/
theorem norm_gap (v w : E) :
    (Norm.norm (v+w) + Norm.norm (v-w) - 2 * Norm.norm w) * Norm.norm w <=
      Norm.norm v ^ 2 := by
  have h := parallelogram_law_with_norm Real v w
  linarith only [h, sq_nonneg (Norm.norm (v+w) - Norm.norm w),
    sq_nonneg (Norm.norm (v-w) - Norm.norm w)]

/-- Pointwise bound with the singular pair explicitly excluded. -/
theorem pairExcess_le {v u : E} (ne : Not (u = v)) {r : Real} (hr : 0 < r) :
    pairExcess r v u <= Norm.norm v ^ 2 / Norm.norm (u-v) / r := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have h : pairExcess r v u * Norm.norm (HSMul.hSMul r (u-v)) <= Norm.norm v ^ 2 :=
    norm_gap v _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm r] at h
  rw [div_div]
  have pos := mul_pos hd hr
  apply le_of_mul_le_mul_right _ pos
  exact h.trans_eq ((div_eq_iff pos.ne').mp rfl)

/-- Total coefficient for the ordered distinct pairs of the set. -/
def penalty [DecidableEq E] (s : Finset E) : Real :=
  s.sum fun v => (s.erase v).sum fun u => Norm.norm v ^ 2 / Norm.norm (u-v)

/-- At fixed positive scale the sum of pair costs is at most the
    explicit coefficient divided by the scale. -/
theorem total_le [DecidableEq E] (s : Finset E) {r : Real} (hr : 0 < r) :
    (s.sum fun v => (s.erase v).sum fun u => pairExcess r v u) <= penalty s / r := by
  simp only [penalty, Finset.sum_div]
  exact Finset.sum_le_sum fun v _ =>
    Finset.sum_le_sum fun _ hu => pairExcess_le (Finset.mem_erase.mp hu).1 hr

end ProjectionOverlap

end
