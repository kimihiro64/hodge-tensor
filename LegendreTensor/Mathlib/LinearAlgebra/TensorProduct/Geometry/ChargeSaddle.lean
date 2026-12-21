/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PriceEnvelope
import Mathlib.Topology.Sion

/-!
# Choosing all clipped cost multipliers at once

Each logarithmic cost is multiplied by a number in a closed interval.
A fixed interval endpoint pays a mandatory cost. An interval from zero
to a cap charges the positive part. Minimax supplies a single choice
at ties for the entire simplex of placements.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

variable {D K : Type*} {J : D -> Type*} [Fintype D] [Fintype K]
    [forall i, Fintype (J i)] (L : (i : D) -> J i -> K -> Real)
    {lo hi t : D -> Real} {a : K -> Real}

/-- Pay a chosen amount on each group, before taking a worst case. -/
def charge (a : K -> Real) (t : D -> Real) : Real :=
  Finset.univ.sum fun i => t i * Real.log (expBill (L i) a)

/-- Clip each cost separately. The first amount is mandatory. -/
def clipped (lo hi : D -> Real) (a : K -> Real) : Real :=
  Finset.univ.sum fun i => max (lo i * Real.log (expBill (L i) a))
    (hi i * Real.log (expBill (L i) a))

/-- All multipliers are admissible and every strict sign pins its
own endpoint. A zero log cost leaves the multiplier unconstrained
inside its closed interval. -/
def ActiveCharge (lo hi : D -> Real) (a : K -> Real) (t : D -> Real) : Prop :=
  And (Membership.mem (Set.Icc lo hi) t) (forall i,
    And (Real.log (expBill (L i) a) < 0 -> t i = lo i)
      (0 < Real.log (expBill (L i) a) -> t i = hi i))

private theorem endpoint_le {x l h y : Real} (hl : l <= y) (hh : y <= h) :
    y * x <= max (l * x) (h * x) := by
  rcases le_total 0 x with hx | hx
  next => exact (mul_le_mul_of_nonneg_right hh hx).trans (le_max_right _ _)
  next => exact (mul_le_mul_of_nonpos_right hl hx).trans (le_max_left _ _)

/-- The clipped cost bounds every simultaneous charge. -/
theorem charge_le (ht : Membership.mem (Set.Icc lo hi) t) (a : K -> Real) :
    charge L a t <= clipped L lo hi a :=
  Finset.sum_le_sum fun i _ => endpoint_le (ht.1 i) (ht.2 i)

/-- Complementarity is equivalent to attaining the clipped price. -/
theorem charge_eq_iff (ht : Membership.mem (Set.Icc lo hi) t) :
    charge L a t = clipped L lo hi a <-> ActiveCharge L lo hi a t := by
  unfold charge clipped
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => endpoint_le (ht.1 i) (ht.2 i))]
  constructor
  next =>
    intro h
    refine And.intro ht (fun i => And.intro (fun neg => ?_) (fun pos => ?_))
    next =>
      apply le_antisymm _ (ht.1 i)
      apply le_of_not_gt
      intro l
      exact (mul_lt_mul_of_neg_right l neg).not_ge
        ((le_max_left _ _).trans_eq (h i (Finset.mem_univ i)).symm)
    next =>
      apply le_antisymm (ht.2 i)
      apply le_of_not_gt
      intro l
      exact (mul_lt_mul_of_pos_right l pos).not_ge
        ((le_max_right _ _).trans_eq (h i (Finset.mem_univ i)).symm)
  next =>
    intro h i _
    apply le_antisymm (endpoint_le (ht.1 i) (ht.2 i))
    rcases lt_trichotomy (Real.log (expBill (L i) a)) 0 with neg | eq | pos
    next =>
      rw [(h.2 i).1 neg]
      exact max_le le_rfl (mul_le_mul_of_nonpos_right ((ht.1 i).trans (ht.2 i)) neg.le)
    next => simp [eq]
    next =>
      rw [(h.2 i).2 pos]
      exact max_le (mul_le_mul_of_nonneg_right ((ht.1 i).trans (ht.2 i)) pos.le) le_rfl

omit [Fintype D] in
/-- Maximizers exist even before the placement is optimized. -/
theorem exists_active (bounds : lo <= hi) (a : K -> Real) :
    Exists fun t => ActiveCharge L lo hi a t := by
  let t i := if 0 < Real.log (expBill (L i) a) then hi i else lo i
  have ht : Membership.mem (Set.Icc lo hi) t := by
    constructor
    next => intro i; unfold t; split <;> first | exact le_rfl | exact bounds i
    next => intro i; unfold t; split <;> first | exact le_rfl | exact bounds i
  exact Exists.intro t (And.intro ht (fun i =>
    And.intro (fun h => ite_eq_right h.asymm) (fun h => ite_eq_left h)))

variable [forall i, Nonempty (J i)]

/-- Nonnegative charges preserve convexity in the common placement. -/
theorem charge_convex (ht : 0 <= t) :
    ConvexOn Real (weightSpace K) (fun a => charge L a t) := by
  refine And.intro weightSpace_convex ?_
  intro x hx y hy r s hr hs hrs
  simp only [charge, smul_eq_mul, Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := (logBill_convex (L i)).2 hx hy hr hs hrs
  simp only [smul_eq_mul] at h
  rw [mul_left_comm r (t i), mul_left_comm s (t i), <- mul_add]
  exact mul_le_mul_of_nonneg_left h (ht i)

omit [forall i, Nonempty (J i)] in
/-- In the multiplier variable the objective is affine. -/
theorem charge_concave (lo hi : D -> Real) (a : K -> Real) :
    ConcaveOn Real (Set.Icc lo hi) (charge L a) := by
  refine And.intro (convex_Icc lo hi) ?_
  intro x _ y _ r s _ _ _
  simp only [charge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_add_distrib, add_mul, mul_assoc]
  exact le_rfl

variable [Nonempty K]

/-- One placement and one multiplier vector form a saddle. The multipliers
are chosen once for all comparison placements. -/
theorem charge_saddle (nn : 0 <= lo) (bounds : lo <= hi) :
    Exists fun a => And (NetworkWeights a) (Exists fun t =>
      And (Membership.mem (Set.Icc lo hi) t)
        (IsSaddlePointOn (weightSpace K) (Set.Icc lo hi) (charge L) a t)) := by
  refine Sion.exists_isSaddlePointOn weightSpace_nonempty weightSpace_convex
    weightSpace_compact ?_ ?_ (convex_Icc lo hi) (Set.nonempty_Icc.mpr bounds)
    isCompact_Icc ?_ ?_
  next =>
    intro t _
    have c : Continuous (fun a => charge L a t) :=
      continuous_finsetSum (f := fun i a => t i * Real.log (expBill (L i) a))
        _ (fun i _ => continuous_const.mul (logBill_continuous (L i)))
    exact c.continuousOn.lowerSemicontinuousOn
  next =>
    intro t ht
    exact (charge_convex L (nn.trans ht.1)).quasiconvexOn
  next =>
    intro a _
    have c : Continuous (charge L a) :=
      continuous_finsetSum (f := fun i (t : D -> Real) => t i * Real.log (expBill (L i) a))
        _ (fun i _ => (continuous_apply i).mul continuous_const)
    exact c.continuousOn.upperSemicontinuousOn
  next =>
    exact fun a _ => (charge_concave L lo hi a).quasiconcaveOn

/-- The same multiplier vector supports the minimum against every
placement. Thus every optimizer admits a consistent choice at ties. -/
theorem clipped_support (nn : 0 <= lo) (bounds : lo <= hi) :
    Exists fun a => And (NetworkWeights a) (Exists fun t =>
      And (Membership.mem (Set.Icc lo hi) t)
        (forall b, NetworkWeights b -> clipped L lo hi a <= charge L b t)) := by
  have m := charge_saddle L nn bounds
  have v := m.choose_spec.2
  have r := exists_active L bounds m.choose
  refine Exists.intro _ (And.intro m.choose_spec.1 (Exists.intro _
    (And.intro v.choose_spec.1 ?_)))
  intro b hb
  rw [<- (charge_eq_iff L r.choose_spec.1).mpr r.choose_spec]
  exact v.choose_spec.2 b hb _ r.choose_spec.1

end TensorGeometry.WeightedCut

end
