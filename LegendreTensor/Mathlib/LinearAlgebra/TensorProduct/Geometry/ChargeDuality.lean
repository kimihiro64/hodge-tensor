/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ChargeSaddle

/-!
# An exact certificate for joint optimization with excess costs

For each group, a probability vector on its rows gives an affine
upper bound on the margin. All groups use the same placement.
At an optimum there is one set of multipliers attaining equality,
including when multiple group costs vanish simultaneously.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {D K : Type*} {J : D -> Type*} [Fintype D] [Fintype K]
    [forall i, Fintype (J i)] (L : (i : D) -> J i -> K -> Real)
    {lo hi t : D -> Real} {a : K -> Real}

variable {p : (i : D) -> J i -> Real}

/-- A legal multiplier and row distribution certificate. -/
def ChargeWitness (lo hi t : D -> Real) (p : (i : D) -> J i -> Real) : Prop :=
  And (Membership.mem (Set.Icc lo hi) t) (forall i, NetworkWeights (p i))

/-- The signed sum of the group penalties at one column. -/
def chargeColumn (t : D -> Real) (p : (i : D) -> J i -> Real) (k : K) : Real :=
  Finset.univ.sum fun i => t i * penalty (L i) (p i) k

/-- A common upper bound across all columns. -/
def chargeCap [Nonempty K] (t : D -> Real) (p : (i : D) -> J i -> Real) : Real :=
  Finset.univ.sup' Finset.univ_nonempty (chargeColumn L t p)

/-- The normalized shares are taken at the same placement in every group. -/
def groupShares (a : K -> Real) (i : D) : J i -> Real := rowShare (L i) a

variable [forall i, Nonempty (J i)]

/-- A mixture of column penalties dominates the signed margin, before
bounding that mixture by its largest column. -/
theorem charge_average (nn : 0 <= lo) (ha : NetworkWeights a)
    (w : ChargeWitness lo hi t p) :
    -clipped L lo hi a <= Finset.univ.sum fun k => a k * chargeColumn L t p k := by
  have ht := nn.trans w.1.1
  apply (neg_le_neg (charge_le L w.1 a)).trans
  have all := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (margin_support (L i) ha (w.2 i)) (ht i))
  simp only [margin, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum] at all
  simp only [charge, chargeColumn, Finset.mul_sum]
  rw [Finset.sum_comm] at all
  simpa only [mul_left_comm (t _) (a _)] using all

variable [Nonempty K]

/-- A uniform upper bound for every placement. -/
theorem charge_weak (nn : 0 <= lo) (ha : NetworkWeights a)
    (w : ChargeWitness lo hi t p) : -clipped L lo hi a <= chargeCap L t p := by
  have h (k : K) : chargeColumn L t p k <= chargeCap L t p :=
    Finset.le_sup' (chargeColumn L t p) (Finset.mem_univ k)
  have r := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => mul_le_mul_of_nonneg_left (h k) (ha.1 k))
  rw [<- Finset.sum_mul, ha.2, one_mul] at r
  exact (charge_average L nn ha w).trans r

omit [Nonempty K] in
/-- Differentiate with the joint multipliers fixed. This avoids
taking the derivative of a maximum at a tie. -/
theorem charge_toward (a : K -> Real) (t : D -> Real) (k : K) :
    HasDerivAt (fun r => charge L (toward a k r) t)
      (-charge L a t - chargeColumn L t (groupShares L a) k) 0 := by
  have e := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i r => t i * Real.log (expBill (L i) (toward a k r)))
    (A' := fun i => t i * (margin (L i) a - penalty (L i) (rowShare (L i) a) k))
    (fun i _ => (logBill_toward (L i) a k).const_mul (t i))
  simp only [margin, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at e
  exact e

omit [Nonempty K] in
/-- A lower support of the clipped cost that agrees at a placement
bounds every column using that placement's own shares. -/
theorem charge_bound_of_support (ha : NetworkWeights a)
    (ht : Membership.mem (Set.Icc lo hi) t)
    (h : forall b, NetworkWeights b -> clipped L lo hi a <= charge L b t) :
    And (ActiveCharge L lo hi a t) (forall k,
      chargeColumn L t (groupShares L a) k <= -clipped L lo hi a) := by
  have e := le_antisymm (charge_le L ht a) (h a ha)
  refine And.intro ((charge_eq_iff L ht).mp e) ?_
  intro k
  have s := segment_min_slope (charge_toward L a t k)
    (fun r hr hs => by rw [toward_zero, e]; exact h _ (toward_weights ha k hr hs))
  rw [e] at s
  exact sub_nonneg.mp s

/-- The clipped cost is minimized at the proposed placement exactly when
there is one compatible choice of multipliers at all its ties that
passes the column tests with the actual shares. -/
theorem clipped_optimal_iff (nn : 0 <= lo) (bounds : lo <= hi) (ha : NetworkWeights a) :
    (forall b, NetworkWeights b -> clipped L lo hi a <= clipped L lo hi b) <->
      Exists fun t => And (ActiveCharge L lo hi a t)
        (forall k, chargeColumn L t (groupShares L a) k <= -clipped L lo hi a) := by
  constructor
  next =>
    intro best
    have s := clipped_support L nn bounds
    have v := s.choose_spec.2
    exact Exists.intro v.choose (charge_bound_of_support L ha v.choose_spec.1
      (fun b hb => (best _ s.choose_spec.1).trans (v.choose_spec.2 b hb)))
  next =>
    intro r b hb
    have w : ChargeWitness lo hi r.choose (groupShares L a) :=
      And.intro r.choose_spec.1.1 (fun i => rowShare_weights (L i) a)
    apply neg_le_neg_iff.mp
    exact (charge_weak L nn hb w).trans
      ((Finset.sup'_le_iff _ _).mpr fun k _ => r.choose_spec.2 k)

/-- The maximum signed margin equals an attained upper certificate.
Together with charge_weak this gives both extrema. -/
theorem charge_duality (nn : 0 <= lo) (bounds : lo <= hi) :
    Exists fun a => And (NetworkWeights a) (Exists fun t =>
      And (ActiveCharge L lo hi a t)
        (-clipped L lo hi a = chargeCap L t (groupShares L a))) := by
  have s := clipped_support L nn bounds
  have v := s.choose_spec.2
  have r := charge_bound_of_support L s.choose_spec.1 v.choose_spec.1 v.choose_spec.2
  have w : ChargeWitness lo hi v.choose (groupShares L s.choose) :=
    And.intro v.choose_spec.1 (fun i => rowShare_weights (L i) s.choose)
  exact Exists.intro _ (And.intro s.choose_spec.1 (Exists.intro _ (And.intro r.1
    (le_antisymm (charge_weak L nn s.choose_spec.1 w)
      ((Finset.sup'_le_iff _ _).mpr fun k _ => r.2 k)))))

/-- A global failure of strict gain over a fixed charge is witnessed by
one multiplier vector and one distribution per group. -/
theorem charge_reject_iff (nn : 0 <= lo) (bounds : lo <= hi) (h : Real) :
    (forall a, NetworkWeights a -> -clipped L lo hi a <= h) <->
      Exists fun t => Exists fun p => And (ChargeWitness lo hi t p) (chargeCap L t p <= h) := by
  constructor
  next =>
    intro noGain
    have s := charge_duality L nn bounds
    have v := s.choose_spec.2
    have w : ChargeWitness lo hi v.choose (groupShares L s.choose) :=
      And.intro v.choose_spec.1.1 (fun i => rowShare_weights (L i) s.choose)
    exact Exists.intro _ (Exists.intro _ (And.intro w
      (v.choose_spec.2.symm.trans_le (noGain _ s.choose_spec.1))))
  next =>
    intro cert a ha
    have v := cert.choose_spec
    exact (charge_weak L nn ha v.choose_spec.1).trans v.choose_spec.2

end TensorGeometry.WeightedCut

end
