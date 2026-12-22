/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SelectedPrice
import PeriodExchange

/-!
# Measuring the gap for the period response

Calibrate the weight in the actual comparison using a unit block for
each scalar tuple. At zero error all implementations pay at least
this much. At positive allowance one can minimize jointly over fixed
supports at the original memory and rank.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint
open FiniteChannel FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

set_option maxHeartbeats 1200000 in
-- Specialize the full operator price to the finite image of the response map.
theorem distinct_responses {t s : Nat} {A : Fin (8*t) -> ZMod (2^t)}
    (price : responseDimension A s) :
    Function.Injective (fun z => fun i => response A s i z) := by
  classical
  let w := fun z => fun i => response A s i z
  let pool := Finset.univ.image w
  let j := fun z => (Subtype.mk (w z) (Finset.mem_image_of_mem w (Finset.mem_univ z)) : pool)
  let T : Templates Complex (Prod (Fin (8*t)) (Fin (8*s+1))) (fun _ : pool => 1) :=
    fun b i => HSMul.hSMul (b.val i) (1 : Module.End Complex (Fin 1 -> Complex))
  have cost := price pool (fun _ => 1) T (fun z _ b => forall k, b k = j z) 1 0
    (by decide) (by simp) (fun z => unit_closure (fun b : pool => b.val) (j z))
  have enough : 2^t <= pool.card := by
    rw [<- Fintype.card_coe]
    exact cost.elim id (fun e => False.elim (Nat.lt_irrefl 0 e.1))
  have eq : (Finset.univ.image w).card = (Finset.univ : Finset (ZMod (2^t))).card := by
    refine Nat.le_antisymm Finset.card_image_le ?_
    rw [Finset.card_univ, ZMod.card]
    exact enough
  exact fun x y e => (Finset.card_image_iff.mp eq)
    (Finset.mem_univ x) (Finset.mem_univ y) e

/-- The cost comparison and the exact test concern one set of labels. -/
def selectionPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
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
      exactCost a A /\ memoryFloor a A /\ selectedPrice a A

set_option maxHeartbeats 1300000 in
/-- Keep the allowed selections in the one-sided exchange. -/
theorem selection_of_exchange (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (h : exchangePeriods X p B v x t) : selectionPeriods X p B v x t := by
  refine Exists.elim h.2 fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  have size : 8*t < Fintype.card (ZMod q) := by rw [ZMod.card]; exact data.1
  have price := support_price ht size hR.2.2.2.2
  have lower := exact_cost a A (distinct_responses hR.1)
  exact Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.2.1
      (And.intro lower (And.intro (lower.floor ht) (selected_price price))))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- One period family realizes the scalar test and the joint support bound. -/
theorem not_hodge_period_selection (failure : Not HodgeConjecture) :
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
            exactPeriodTest Y q A v x t /\ selectionPeriods Y q A v x t := by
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
  have price := selection_of_exchange Y q A v x t pos all.2.2.2.2.2
  exact And.intro test price

end
end LegendreTensor.Hodge
