/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CurvePeriods
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.BoundaryPrice

/-!
# Common multiplication boundary on the simultaneous period test

The same period observer and both filtered representatives give one
family of words at every depth. Price that family over all mixtures of
commutative evaluation spaces, allowing unused copies.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane Matrix.Joint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The cost comparison and the exact test concern one set of labels. -/
def boundaryPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  Exists fun q : Nat => Exists fun prime : Nat.Prime q =>
    letI : Fact (Nat.Prime q) := Fact.mk prime
    8*t < q /\ q <= 16*t /\
    Exists fun a : Fin (8*t) -> ZMod q =>
    Exists fun A : Fin (8*t) -> ZMod (2^t) =>
    Exists fun R : Letter t (ZMod q) -> ZMod (2^t) -> Complex =>
      (forall (y : Msg t (ZMod q)) w g,
        score a A R y w g = periodNorm X p v x t (periodIndex t (y w)) (periodIndex t g) /\
        (score a A R y w g = 1 <->
          cycleMatch X p B v t (periodIndex t (y w)) (periodIndex t g))) /\
      actualPrice a A /\ repeatedPrice a A /\ selectedPrice a A /\
      filteredPrice X p v a A /\ (2 <= t -> curvePrice a A /\ curveFamily X p v a A) /\
      (8 <= t -> boundaryPrice a A)

set_option maxHeartbeats 1300000 in
/-- Price the same response words as the simultaneous filtered construction. -/
theorem boundary_of_exchange (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (nz : Not (v.val = 0)) (read : fullRankReadings X p v)
    (h : exchangePeriods X p B v x t) : boundaryPeriods X p B v x t := by
  refine Exists.elim h.2 fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  have size : 8*t < Fintype.card (ZMod q) := by rw [ZMod.card]; exact data.1
  have price := support_price ht size hR.2.2.2.2
  have separate := distinct_responses hR.1
  have lower := actual_price a A separate
  have limit := filtered_price X p v nz read a A separate
  have high : Fintype.card (ZMod q) <= 16*t := by rw [ZMod.card]; exact data.2.1
  have action (h2 : 2 <= t) : curvePrice a A /\ curveFamily X p v a A :=
    And.intro (curve_price a A separate h2 high)
      (curve_family X p v nz read a A h2 size (selected_price price))
  exact Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.2.1
      (And.intro lower (And.intro (repeated_price lower)
        (And.intro (selected_price price) (And.intro limit (And.intro action
          (fun ht => boundary_price a A separate ht high)))))))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- At every depth at least eight the actual boundary still forces the full charge. -/
theorem not_hodge_boundary_periods (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun q : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      0 < q /\ Exists fun v : hodgeClasses Rat Y q =>
        fullRankReadings Y q v /\
        Exists fun n : Nat =>
        Exists fun A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain Y q) =>
        Exists fun x : PeriodDomain Y q =>
          integralPeriods Y q A v.val /\ Membership.mem (periodLattice Y q A) x /\
          liftsEverywhere Y q x /\ forall t : Nat, 0 < t ->
            exactPeriodTest Y q A v x t /\ boundaryPeriods Y q A v x t := by
  refine Exists.elim (not_hodge_period_exchange failure) (fun Y hy => ?_)
  refine Exists.elim hy (fun integral hi => Exists.elim hi (fun smooth hs => ?_))
  refine Exists.elim hs (fun projective hp => Exists.elim hp (fun q hq => ?_))
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q ?_))))
  refine And.intro hq.1 ?_
  refine Exists.elim hq.2 (fun v hv => Exists.intro v (And.intro hv.1 ?_))
  refine Exists.elim hv.2 (fun n hn => Exists.elim hn (fun A ha => Exists.elim ha (fun x h => ?_)))
  refine Exists.intro n (Exists.intro A (Exists.intro x
    (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 ?_)))))
  intro t pos
  have test := (h.2.2.2 t pos).1
  have all := (h.2.2.2 t pos).2
  have nz := nonzero_of_exact Y q A v x (h.2.2.2 1 (by decide)).1
  have price := boundary_of_exchange Y q A v x t pos nz hv.1 all.2.2.2.2.2
  exact And.intro test price

end
end LegendreTensor.Hodge
