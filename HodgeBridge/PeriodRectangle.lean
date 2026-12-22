/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RectanglePoint
import PeriodWidth

/-!
# Exponential dimension for the period family from a spectral plane

Under a hypothetical failure, one observer supplies the coefficients
at every depth. Any Euclidean spectral system over the complex numbers
can price the entire family. No scale or routing conditions are left
as separate inputs.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint
open FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The spectral system is tested on the original period responses. -/
def rectanglePeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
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
      forall (a : Subtype (@IsSiteSet (EuclideanSpace Real (Fin 2))) -> Real)
        (P : forall s : Subtype (@IsSiteSet (EuclideanSpace Real (Fin 2))),
          RingHom (Classes.{0, 0, 0} s.val Complex) NNReal),
        IsSpectralSystem a P ->
        forall (J : Type) [Fintype J] (d : J -> Nat)
          (T : Templates Complex (Letter t (ZMod q)) d)
          (S : ZMod (2 ^ t) -> Selection J) (m r k : Nat),
          0 < m -> t^10 * r <= m -> m <= 2 ^ (k * t) -> 2 ^ (13 * k + 10) <= t ->
          (forall z, inClosure T r (S z) (scalar m A z)) ->
          2^t < (Finset.univ.sum d)^1093

set_option maxHeartbeats 1300000 in
/-- Use exactly the occupied set of the eleven sites at the actual
message bit count. The choice of system can follow the coefficients. -/
theorem rectangle_of_width (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (h : widthPeriods X p B v x t) : rectanglePeriods X p B v x t := by
  refine Exists.elim h fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  refine Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.1 ?_)))))))
  intro scale P H
  have low : 8*t < q := data.1
  have big : 12 <= Fintype.card (ZMod q)^2 * t := by
    rw [ZMod.card]
    have qmin : 9 <= q := by omega
    exact le_trans (by norm_num : 12 <= 9^2*1)
      (Nat.mul_le_mul (Nat.pow_le_pow_left qmin 2) ht)
  exact hR.2 (H.exchange big)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- One period family realizes the scalar test and the dimension obstruction. -/
theorem not_hodge_period_rectangle (failure : Not HodgeConjecture) :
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
            exactPeriodTest Y q A v x t /\ rectanglePeriods Y q A v x t := by
  refine Exists.elim (not_hodge_period_width failure) (fun Y hy => ?_)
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
  exact And.intro test (rectangle_of_width Y q A v x t pos all)

end
end LegendreTensor.Hodge
