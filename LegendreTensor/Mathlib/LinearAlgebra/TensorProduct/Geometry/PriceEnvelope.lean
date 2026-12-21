/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PriceDuality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Affine supports and derivatives of logarithmic sums

The entropy bound for a single weighted column gives an affine
upper support for the margin. Equality at the cost shares yields
convexity of the negative margin. Its slope toward a vertex is
the current margin less the corresponding column penalty.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {J K : Type*} [Fintype J] [Fintype K] (L : J -> K -> Real)
    {a b : K -> Real} {p : J -> Real}

/-- Column probabilities, as a subset of the ambient real vector space. -/
def weightSpace (K : Type*) [Fintype K] : Set (K -> Real) := {a | NetworkWeights a}

/-- Convexity includes mixtures of boundary placements. -/
theorem weightSpace_convex : Convex Real (weightSpace K) := by
  intro x hx y hy r s hr hs hrs
  change NetworkWeights (fun i => r * x i + s * y i)
  refine And.intro (fun i => add_nonneg (mul_nonneg hr (hx.1 i)) (mul_nonneg hs (hy.1 i))) ?_
  rw [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.mul_sum, hx.2, hy.2]
  rwa [mul_one, mul_one]

/-- A finite probability simplex is compact. -/
theorem weightSpace_compact : IsCompact (weightSpace K) := by
  have c := isCompact_pi_infinite (s := fun _ : K => Set.Icc (0 : Real) 1)
    (fun _ => isCompact_Icc)
  have d : Continuous (fun b : K -> Real => Finset.univ.sum b) :=
    continuous_finsetSum (f := fun (k : K) (b : K -> Real) => b k) _
      (fun k _ => continuous_apply k)
  have e := c.inter_right (isClosed_eq d (continuous_const (y := (1 : Real))))
  refine Eq.mpr (congrArg IsCompact ?_) e
  apply Set.ext
  intro b
  constructor
  next =>
    intro h
    exact And.intro (fun k => And.intro (h.1 k)
      ((Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ k)).trans h.2.le)) h.2
  next =>
    intro h
    exact And.intro (fun k => (h.1 k).1) h.2

/-- One pure placement suffices for nonemptiness. -/
theorem weightSpace_nonempty [Nonempty K] : (weightSpace K).Nonempty := by
  classical
  let k := Classical.arbitrary K
  refine Exists.intro (fun i => if i = k then 1 else 0) (And.intro (fun i => ?_) ?_)
  next => simp only; split <;> simp
  next => simp

variable [Nonempty J]

/-- The entropy inequality before bounding the average by the largest column. -/
theorem margin_support (ha : NetworkWeights a) (hp : NetworkWeights p) :
    margin L a <= Finset.univ.sum fun k => a k * penalty L p k := by
  rw [penalty_average L p ha]
  have unit : NetworkWeights (fun _ : Unit => 1) := by
    exact And.intro (fun _ => zero_le_one) (by simp)
  have h := weak_duality (fun j (_ : Unit) => rowMix L a j) unit hp
  simpa [margin, expBill, rowMix, dualPrice, penalty] using h

/-- The affine upper support given by the current shares is tight. -/
theorem margin_tight (ha : NetworkWeights a) :
    (Finset.univ.sum fun k => a k * penalty L (rowShare L a) k) = margin L a := by
  rw [penalty_average L _ ha]
  simp only [log_share, add_sub_cancel_left]
  rw [<- Finset.sum_mul, (rowShare_weights L a).2, one_mul]

/-- Continuity in the ambient space also handles zero coordinates. -/
theorem logBill_continuous : Continuous (fun a => Real.log (expBill L a)) := by
  refine Continuous.log ?_ (fun a => (expBill_pos L a).ne')
  apply continuous_finsetSum
  intro j _
  apply Real.continuous_exp.comp
  exact continuous_finsetSum (f := fun (k : K) (b : K -> Real) => b k * L j k) _
    (fun k _ => (continuous_apply k).mul continuous_const)

/-- The log cost is convex since the margin has a tight affine upper
support at every point. -/
theorem logBill_convex :
    ConvexOn Real (weightSpace K) (fun a => Real.log (expBill L a)) := by
  refine And.intro weightSpace_convex ?_
  intro x hx y hy r s hr hs hrs
  let z := HSMul.hSMul r x + HSMul.hSMul s y
  have hz : NetworkWeights z := weightSpace_convex hx hy hr hs hrs
  have hp := rowShare_weights L z
  have h := add_le_add (mul_le_mul_of_nonneg_left (margin_support L hx hp) hr)
    (mul_le_mul_of_nonneg_left (margin_support L hy hp) hs)
  rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib] at h
  simp only [<- mul_assoc, <- add_mul] at h
  have c : r * margin L x + s * margin L y <= margin L z := h.trans_eq (margin_tight L hz)
  simp only [margin, mul_neg, <- neg_add, neg_le_neg_iff] at c
  exact c

open Classical in
/-- The segment from a placement toward a single column. -/
def toward (a : K -> Real) (k : K) (t : Real) (i : K) : Real :=
  (1 - t) * a i + t * (if i = k then 1 else 0)

omit [Fintype K] in
/-- Starting point of the segment. -/
theorem toward_zero (a : K -> Real) (k : K) : toward a k 0 = a := by
  funext i
  simp [toward]

/-- The entire segment remains in the probability simplex. -/
theorem toward_weights (ha : NetworkWeights a) (k : K) {t : Real}
    (lo : 0 <= t) (hi : t <= 1) : NetworkWeights (toward a k t) := by
  classical
  have vertex : NetworkWeights (fun i => if i = k then 1 else 0) := by
    refine And.intro (fun i => ?_) ?_
    next => simp only; split <;> simp
    next => simp
  exact weightSpace_convex ha vertex (sub_nonneg.mpr hi) lo (sub_add_cancel _ _)

omit [Fintype J] [Nonempty J] in
private theorem toward_mix (a : K -> Real) (j : J) (k : K) (t : Real) :
    rowMix L (toward a k t) j = rowMix L a j + t * (L j k - rowMix L a j) := by
  classical
  simp only [rowMix, toward, add_mul, mul_assoc, Finset.sum_add_distrib, <- Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The slope toward a vertex uses the same shares at every vertex. -/
theorem logBill_toward (a : K -> Real) (k : K) :
    HasDerivAt (fun t => Real.log (expBill L (toward a k t)))
      (margin L a - penalty L (rowShare L a) k) 0 := by
  let d j := L j k - rowMix L a j
  let u (j : J) (t : Real) := Real.exp (rowMix L a j + t * d j)
  have hd (j : J) : HasDerivAt (u j) (Real.exp (rowMix L a j) * d j) 0 := by
    simpa [u] using (((hasDerivAt_id' (0 : Real)).mul_const (d j)).const_add (rowMix L a j)).exp
  have hz : HasDerivAt (fun t => expBill L (toward a k t))
      (Finset.univ.sum fun j => Real.exp (rowMix L a j) * d j) 0 := by
    simp only [expBill, toward_mix]
    exact HasDerivAt.fun_sum (A := u)
      (A' := fun j => Real.exp (rowMix L a j) * d j) (fun j _ => hd j)
  have r (j : J) : Real.log (rowShare L a j) - L j k =
      margin L a - d j := by rw [log_share]; unfold d; ring
  have h := hz.log (expBill_pos L _).ne'
  rw [toward_zero] at h
  have e : penalty L (rowShare L a) k =
      margin L a - (Finset.univ.sum fun j => Real.exp (rowMix L a j) * d j) / expBill L a := by
    simp only [penalty, r, mul_sub (rowShare L a _) (margin L a), Finset.sum_sub_distrib]
    rw [<- Finset.sum_mul, (rowShare_weights L a).2, one_mul]
    simp only [rowShare, div_mul_eq_mul_div, Finset.sum_div]
  rwa [e, sub_sub_cancel]

/-- Only the right half of the segment is required at a minimum. -/
theorem segment_min_slope {f : Real -> Real} {r : Real}
    (hd : HasDerivAt f r 0) (hm : forall t, 0 <= t -> t <= 1 -> f 0 <= f t) : 0 <= r := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  have left : Filter.Eventually (fun t : Real => 0 < t) (nhdsWithin 0 (Set.Ioi 0)) :=
    self_mem_nhdsWithin
  have right : Filter.Eventually (fun t : Real => t <= 1) (nhdsWithin 0 (Set.Ioi 0)) :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  apply (left.and right).mono
  intro t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hm t ht.1.le ht.2))

end TensorGeometry.WeightedCut

end
