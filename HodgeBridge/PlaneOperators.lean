/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.PlaneAction
import PlanePeriods

/-!
# Rank loss for the full period translation

The same response family supplies exact comparisons, the individual
dimension bound and the joint rank correction. Local realizations
remain a hypothesis of the price comparison.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- Charge every stored cell once per center. The relative output
correction is bounded by 98304 divided by the sixth power of t. -/
def operatorPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  (7 <= t -> 98304*t^4 < t^10) /\
  Exists fun q : Nat => Exists fun prime : Nat.Prime q =>
    letI : Fact (Nat.Prime q) := Fact.mk prime
    8*t < q /\ q <= 16*t /\
    Exists fun a : Fin (8*t) -> ZMod q =>
    Exists fun A : Fin (8*t) -> ZMod (2^t) =>
    Exists fun R : Letter t (ZMod q) -> ZMod (2^t) -> Complex =>
      responseDimension A (Fintype.card (ZMod q)) /\
      (forall (y : Msg t (ZMod q)) w g,
        score a A R y w g = periodNorm X p v x t (periodIndex t (y w)) (periodIndex t g) /\
        (score a A R y w g = 1 <->
          cycleMatch X p B v t (periodIndex t (y w)) (periodIndex t g))) /\
      operatorPrice a A R (98304*t^4)

set_option maxHeartbeats 1800000 in
theorem operators_of_periods (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (test : exactPeriodTest X p B v x t) (plane : planePeriods X p B v x t) :
    operatorPeriods X p B v x t := by
  constructor
  next =>
    intro ht
    have e : 98304 < t^6 :=
      lt_of_lt_of_le (by norm_num : 98304 < (7:Nat)^6) (Nat.pow_le_pow_left ht 6)
    rw [show t^10 = t^6 * t^4 by ring]
    exact Nat.mul_lt_mul_of_pos_right e (by positivity)
  next =>
    refine Exists.elim plane fun q h => Exists.elim h fun prime data => ?_
    let _ : Fact (Nat.Prime q) := Fact.mk prime
    refine Exists.elim data.2.2.2.2.2.2 fun a reads => ?_
    have inj : Function.Injective a := by
      intro i j eq
      have h := reads.1 (0,0)
      have e : (i,(1:ZMod q)) = (j,1) := h (by simp [address, eq])
      exact congrArg Prod.fst e
    refine Exists.elim reads.2 fun A ha => Exists.elim ha.2.2 fun R hr => ?_
    refine Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1 ?_)))
    refine Exists.intro a (Exists.intro A (Exists.intro R (And.intro ha.1 (And.intro ?_ ?_))))
    next =>
      intro y w g
      exact And.intro ((hr y).1 w g).1 ((hr y).1 w g).2.1
    next =>
      refine operator_price a inj A R ?_ ?_
      next =>
        intro y w g
        have e : periodIndex t (y w) = periodIndex t g <-> y w = g :=
          Iff.intro (fun h => ZMod.val_injective _ (Fin.ext_iff.mp h)) (congrArg (periodIndex t))
        simp only [((hr y).1 w g).1, (test.1 _ _).2, e]
      next =>
        have area : Fintype.card (Prod (ZMod q) (ZMod q)) <= 256*t^2 := by
          rw [Fintype.card_prod, ZMod.card]
          nlinarith only [Nat.mul_le_mul data.2.1 data.2.1]
        exact (Nat.mul_le_mul area data.2.2.1).trans_eq (by ring)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- Keep the same period inputs in the simultaneous matrix comparison. -/
theorem not_hodge_plane_operators (failure : Not HodgeConjecture) :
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
            exactPeriodTest Y q A v x t /\ splitPeriodAgreement Y q A v t /\
            sharedPeriods Y q A v t /\ dimensionPeriods Y q A v t /\
            planePeriods Y q A v x t /\ operatorPeriods Y q A v x t := by
  refine Exists.elim (not_hodge_plane_periods failure) (fun Y hy => ?_)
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
  exact And.intro test (And.intro all.1 (And.intro all.2.1
    (And.intro all.2.2.1 (And.intro all.2.2.2
      (operators_of_periods Y q A v x t test all.2.2.2)))))

end
end LegendreTensor.Hodge
