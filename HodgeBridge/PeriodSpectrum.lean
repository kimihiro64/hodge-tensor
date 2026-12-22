/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExchangePrice
import PeriodWires

/-!
# Spectral comparison on period labels

Under the simultaneous template test, a sufficiently large excess
of the crossed lengths forces a packed product or a correction
above a chosen multiple of straight transport at the same point.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The relative spectral test uses the original plane, coefficients
and local approximation, with no change to the rank budget. -/
def spectrumPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  (9 <= t -> 294912*t^4 < t^10) /\
  Exists fun q : Nat => Exists fun prime : Nat.Prime q =>
    letI : Fact (Nat.Prime q) := Fact.mk prime
    8*t < q /\ q <= 16*t /\
    Fintype.card (Cell t (ZMod q)) = 8*t*q + q^2 /\
    (forall m : Nat, Fintype.card (Prod (Cell t (ZMod q) -> Fin m) (Msg t (ZMod q))) =
      m^(8*t*q + q^2) * (2^t)^(q^2)) /\
    (forall m : Nat, Fintype.card (Prod (Msg t (ZMod q))
      (Prod (Cell t (ZMod q) -> Fin m) (Msg t (ZMod q)))) =
        (2^t)^(q^2) * (m^(8*t*q + q^2) * (2^t)^(q^2))) /\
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
      oneExchangePrice a A R (294912*t^4) /\
      blockPrice a A R (294912*t^4) /\ wirePrice A (294912*t^4) (ZMod q) /\
      spectralPrice A (294912*t^4) (ZMod q)

set_option maxHeartbeats 1300000 in
-- Preserve the witnesses of the nested plane and polynomial tests.
theorem spectrum_of_wires (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (h : wirePeriods X p B v x t) : spectrumPeriods X p B v x t := by
  refine And.intro h.1 ?_
  refine Exists.elim h.2 fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2.2.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  refine Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (And.intro data.2.2.1 (And.intro data.2.2.2.1 (And.intro data.2.2.2.2.1 ?_))))))
  refine Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.1
    (And.intro hR.2.1 (And.intro hR.2.2.1 (And.intro hR.2.2.2.1
      (And.intro hR.2.2.2.2.1 (And.intro hR.2.2.2.2.2.1 ?_))))))))
  exact And.intro hR.2.2.2.2.2.2 (spectral_price hR.2.2.2.2.2.2)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- One observer gives the spectral comparison at every positive depth. -/
theorem not_hodge_period_spectrum (failure : Not HodgeConjecture) :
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
            exchangePeriods Y q A v x t /\ blockPeriods Y q A v x t /\
            wirePeriods Y q A v x t /\ spectrumPeriods Y q A v x t := by
  refine Exists.elim (not_hodge_period_wires failure) (fun Y hy => ?_)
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
      (And.intro all.2.2.2.2.1 (And.intro all.2.2.2.2.2.1
        (And.intro all.2.2.2.2.2.2.1 (And.intro all.2.2.2.2.2.2.2
          (spectrum_of_wires Y q A v x t all.2.2.2.2.2.2.2)))))))))

end
end LegendreTensor.Hodge
