/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BoundaryRatios

/-!
# Recovering a phase from distinctions between pairs of points
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

open Topology

variable (X : CycleBase) (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X)))
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real) (r : Real)
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

/-- Uniform limits of regular ratios on the marked circles. -/
abbrev rimClosure := (rimRatios X O V t w r inside).topologicalClosure

/-- Distinguish different phases only. The testing functions may vary
with the pair. Each function and its conjugate must be approximable. -/
def distinguishesPhase : Prop :=
  forall a b : rimEnds X V t w r,
    Not (endPhase X V t w r a = endPhase X V t w r b) ->
      Exists fun h : ContinuousMap (rimEnds X V t w r) Complex =>
        Membership.mem (rimClosure X O V t w r inside) h /\
        Membership.mem (rimClosure X O V t w r inside) (star h) /\ Not (h a = h b)

section Readings

variable {B : Type} [TopologicalSpace B]
    (j : ContinuousMap (rimEnds X V t w r) B)

/-- Work on the space of simultaneous readings. Its coordinate
functions separate points even when the original boundary has fibers. -/
private def onReadings : StarSubalgebra Complex (ContinuousMap B Complex) where
  carrier := {h | Membership.mem (rimClosure X O V t w r inside) (h.comp j) /\
    Membership.mem (rimClosure X O V t w r inside) (star (h.comp j))}
  add_mem' := by
    intro f g hf hg
    let A := rimClosure X O V t w r inside
    change Membership.mem A (f.comp j + g.comp j) /\
      Membership.mem A (star (f.comp j + g.comp j))
    rw [star_add]
    exact And.intro (A.add_mem hf.1 hg.1) (A.add_mem hf.2 hg.2)
  mul_mem' := by
    intro f g hf hg
    let A := rimClosure X O V t w r inside
    change Membership.mem A (f.comp j * g.comp j) /\
      Membership.mem A (star (f.comp j * g.comp j))
    rw [star_mul]
    exact And.intro (A.mul_mem hf.1 hg.1) (A.mul_mem hg.2 hf.2)
  algebraMap_mem' := by
    intro z
    let A := rimClosure X O V t w r inside
    exact And.intro (A.algebraMap_mem z) (A.algebraMap_mem (star z))
  star_mem' := by
    intro f hf
    let A := rimClosure X O V t w r inside
    change Membership.mem A (star (f.comp j)) /\ Membership.mem A (star (star (f.comp j)))
    rw [star_star]
    exact And.intro hf.2 hf.1

end Readings

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
/-- The compact image of all admissible readings can be much smaller
than the boundary. The phase descends to that image and can be
approximated by a single regular quotient to arbitrary accuracy. -/
theorem phase_from_pairs (sep : distinguishesPhase X O V t w r inside) :
    Membership.mem (rimClosure X O V t w r inside) (endPhase X V t w r) := by
  let T := rimEnds X V t w r
  let A := rimClosure X O V t w r inside
  let I := Subtype (fun h : ContinuousMap T Complex =>
    Membership.mem A h /\ Membership.mem A (star h))
  let read : T -> I -> Complex := fun x i => i.val x
  have cr : Continuous read := continuous_pi (fun i => i.val.continuous)
  let B := Set.range read
  have compact : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_range cr)
  let j : ContinuousMap T B := ContinuousMap.mk _ cr.rangeFactorization
  have surj : Function.Surjective j := Set.rangeFactorization_surjective
  have quot : IsQuotientMap j := j.continuous.isClosedMap.isQuotientMap j.continuous surj
  let v := endPhase X V t w r
  have same : Function.FactorsThrough v j := by
    intro x y eq
    by_contra ne
    refine Exists.elim (sep x y ne) fun h hh => hh.2.2 ?_
    let i : I := Subtype.mk h (And.intro hh.1 hh.2.1)
    exact congrArg (fun b : B => b.val i) eq
  let F := quot.lift v same
  have idv : F.comp j = v := quot.lift_comp v same
  let S := onReadings X O V t w r inside j
  have separates : S.toSubalgebra.SeparatesPoints := by
    intro x y ne
    have somei : Exists fun i : I => Not (x.val i = y.val i) := by
      by_contra! eq
      exact ne (Subtype.ext (funext eq))
    refine Exists.elim somei fun i hi => ?_
    let f : ContinuousMap B Complex := ContinuousMap.mk (fun b => b.val i)
      ((continuous_apply i).comp continuous_subtype_val)
    have mem : Membership.mem S f := i.property
    exact Exists.intro f (And.intro (Exists.intro f (And.intro mem rfl)) hi)
  have full := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    S separates
  have dense : Membership.mem (closure (S : Set (ContinuousMap B Complex))) F := by
    rw [<- StarSubalgebra.topologicalClosure_coe, full]
    trivial
  let P := ContinuousMap.compRightContinuousMap Complex j
  have closed : IsClosed (A : Set (ContinuousMap T Complex)) :=
    (rimRatios X O V t w r inside).isClosed_topologicalClosure
  have sub : closure (S : Set (ContinuousMap B Complex)) <=
      Set.preimage P (A : Set (ContinuousMap T Complex)) :=
    closure_minimal (fun _ h => h.1) (closed.preimage P.continuous)
  change Membership.mem A v
  rw [<- idv]
  exact sub dense

end
end LegendreTensor.Hodge
