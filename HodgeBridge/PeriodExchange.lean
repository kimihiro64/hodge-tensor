/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FourierExchange
import PlaneOperators

/-!
# Coherent exchange of period messages

At every positive depth the plane comparison gives both a two-memory
exchange and a one-sided exchange using the dyadic character transform.
The comparison is conditional on the same simultaneous approximation.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- Budget for coherent exchange over all pairs of period messages.
The one-sided variant keeps all auxiliary memory on the same side. -/
def exchangePeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  (9 <= t -> 294912*t^4 < t^10) /\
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
      operatorPrice a A R (98304*t^4) /\
      exchangePrice a A R (294912*t^4) /\
      oneExchangePrice a A R (294912*t^4)

set_option maxHeartbeats 1200000 in
-- The two products use different register shapes and the same plane coefficients.
theorem exchange_of_operators (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (h : operatorPeriods X p B v x t) : exchangePeriods X p B v x t := by
  constructor
  next =>
    intro ht
    have e : 294912 < t^6 :=
      lt_of_lt_of_le (by norm_num : 294912 < (9:Nat)^6) (Nat.pow_le_pow_left ht 6)
    rw [show t^10 = t^6 * t^4 by ring]
    exact Nat.mul_lt_mul_of_pos_right e (by positivity)
  next =>
    refine Exists.elim h.2 fun q hq => Exists.elim hq fun prime data => ?_
    let _ : Fact (Nat.Prime q) := Fact.mk prime
    refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
    refine Exists.elim hA fun R hR => ?_
    refine Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1 ?_)))
    refine Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.1
      (And.intro hR.2.1 (And.intro hR.2.2 ?_)))))
    rw [show 294912*t^4 = 3*(98304*t^4) by ring]
    exact And.intro (exchange_price hR.2.2) (one_exchange_price hR.2.2)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- All controls and the two exchanges use the same period comparison. -/
theorem not_hodge_period_exchange (failure : Not HodgeConjecture) :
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
            planePeriods Y q A v x t /\ operatorPeriods Y q A v x t /\
            exchangePeriods Y q A v x t := by
  refine Exists.elim (not_hodge_plane_operators failure) (fun Y hy => ?_)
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
    (And.intro all.2.2.1 (And.intro all.2.2.2.1
      (And.intro all.2.2.2.2 (exchange_of_operators Y q A v x t all.2.2.2.2))))))

end
end LegendreTensor.Hodge
