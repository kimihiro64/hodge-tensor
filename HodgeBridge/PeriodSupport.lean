/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RectanglePoint
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SupportPrice
import PeriodExchange

/-!
# Compatible tuples for the period family

Keep all cells on a single message while forming the simultaneous
comparison. The same period coefficients specify the local matrices
and the subset of tuples whose dimensions enter the cost.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint
open FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The cost comparison and the exact test concern one set of labels. -/
def supportPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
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
      supportPrice a A

set_option maxHeartbeats 1300000 in
/-- Keep the allowed selections in the one-sided exchange. -/
theorem support_of_exchange (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (h : exchangePeriods X p B v x t) : supportPeriods X p B v x t := by
  refine Exists.elim h.2 fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  have size : 8*t < Fintype.card (ZMod q) := by rw [ZMod.card]; exact data.1
  have price := support_price ht size hR.2.2.2.2
  exact Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.2.1 price)))))))

/-- A spectral plane supplies all the placements at depth at least seven. -/
def planeSupportPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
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
      forall (b : Subtype (@IsSiteSet (EuclideanSpace Real (Fin 2))) -> Real)
        (P : forall s : Subtype (@IsSiteSet (EuclideanSpace Real (Fin 2))),
          RingHom (Classes.{0, 0, 0} s.val Complex) NNReal),
        IsSpectralSystem b P ->
        let M := q^2*t
        let C := Fintype.card (Cell t (ZMod q))
        Exists fun w : Real => 0 < w /\ w <= 21/10 /\
        forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t (ZMod q)) d)
          (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
          0 < m -> t^10 * r <= m -> (forall z, inClosure T r (S z) (scalar m A z)) ->
          let n := Fintype.card (Prod (Cell t (ZMod q) -> Fin m) (Msg t (ZMod q)))
          let D := Finset.univ.sum d
          let s := tupleMass d (compatible a d m S)
          let excluded := tupleMass d (fun b => Not (compatible a d m S b))
          0 < s /\ s + excluded = D^C /\ s <= D^C /\
          (forall h : Nat, 0 < h -> jointCost w (packedBill M h s)
            (rankBill M n (t^10) (294912*t^4))) /\
          (rankBill M n (t^10) (294912*t^4) <= 0 -> 2^M < s^28 /\ 2^t < D^56) /\
          (forall k : Nat, m <= 2 ^ (k * t) -> 2 ^ (13 * k + 10) <= t ->
            2^M < s^28 /\ 2^t < D^56)

set_option maxHeartbeats 1600000 in
/-- One scale works for every list, padding parameter and memory size. -/
theorem plane_of_support (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 7 <= t) (h : supportPeriods X p B v x t) :
    planeSupportPeriods X p B v x t := by
  refine Exists.elim h fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  refine Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.1 ?_)))))))
  intro b P plane
  have low : 8*t < q := data.1
  have big : 21840 <= Fintype.card (ZMod q)^2 * t := by
    rw [ZMod.card]
    have qmin : 57 <= q := by omega
    exact le_trans (by norm_num : 21840 <= 57^2*7)
      (Nat.mul_le_mul (Nat.pow_le_pow_left qmin 2) ht)
  have cost := hR.2 big (plane.exchange (by omega))
  rw [ZMod.card] at cost
  exact cost

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- One period family realizes the scalar test and the joint support bound. -/
theorem not_hodge_period_support (failure : Not HodgeConjecture) :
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
            exactPeriodTest Y q A v x t /\ supportPeriods Y q A v x t /\
              (7 <= t -> planeSupportPeriods Y q A v x t) := by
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
  have price := support_of_exchange Y q A v x t pos all.2.2.2.2.2
  exact And.intro test (And.intro price (fun ht => plane_of_support Y q A v x t ht price))

end
end LegendreTensor.Hodge
