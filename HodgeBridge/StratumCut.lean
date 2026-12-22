/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CircleClamp

/-!
# One scalar cut on a stratum at the actual homology degree
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) (k : Nat) (z : X.left)
    (U V : Opens (TopCat.of (ComplexPoint X))) (t : ContinuousMap V Complex)
    (w : ContinuousMap V Real) (move : ContinuousMap (Prod V Complex) V) (r : Real)
    (q : ContinuousMap V Complex)

/-- Close the marked zeros in the ambient Zariski topology. -/
def markedCut : Closeds X.left :=
  Closeds.mk (closure (Set.image (fun y : V => Point.underlying (X := X) y.val)
    {y | w y = 0 /\ q y = 0})) isClosed_closure

/-- The scalar need only have this one algebraic level along the
marked set. No level condition on the other points is required. -/
def markedZero : Prop :=
  Exists fun C : Closeds X.left => forall y : V, w y = 0 ->
    (Membership.mem (C : Set X.left) (Point.underlying (X := X) y.val) <-> q y = 0)

variable (collar : diskCollar U V t w move r) (fit : circleFit V t w r q)
    (mark : forall y : V, w y = 0 ->
      Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val))

include collar fit mark in
/-- One nonzero point on the boundary of an occupied disk excludes
the generic point of the old component from the new cut. -/
theorem marked_proper (algebraic : markedZero X V w q) :
    markedCut X V w q <= pointClosed X z /\
    Not (Membership.mem (markedCut X V w q : Set X.left) z) := by
  have incl : markedCut X V w q <= pointClosed X z := by
    apply closure_minimal _ (pointClosed X z).isClosed
    intro a ha
    refine Exists.elim ha fun y hy => ?_
    rw [<- hy.2]
    exact mark y hy.1.1
  refine And.intro incl ?_
  intro bad
  refine Exists.elim algebraic fun C hc => ?_
  have sub : markedCut X V w q <= C := by
    apply closure_minimal _ C.isClosed
    intro a ha
    refine Exists.elim ha fun y hy => ?_
    rw [<- hy.2]
    exact (hc y hy.1.1).mpr hy.1.2
  have full : pointClosed X z <= C :=
    closure_minimal (Set.singleton_subset_iff.mpr (sub bad)) C.isClosed
  have empty : markedCut X V w q <= (Bot.bot : Closeds X.left) := by
    apply closure_minimal _ (Bot.bot : Closeds X.left).isClosed
    intro a ha
    refine Exists.elim ha fun y hy => ?_
    let u := move (y,(r : Complex))
    have edge : t u = (r : Complex) /\ w u = 0 := collar.2.2.2.1 _ _ hy.1.1
    have size : Norm.norm (t u) = r := by
      rw [edge.1, Complex.norm_real, Real.norm_of_nonneg collar.1.le]
    have val := (hc u edge.2).mp (full (mark u edge.2))
    have gap := fit u edge.2 size
    rw [val, zero_sub, norm_neg, size] at gap
    exact False.elim ((lt_irrefl _) gap)
  exact empty bad

include collar fit mark in
theorem marked_depth (algebraic : markedZero X V w q) (hz : Order.coheight z = k) :
    codimAtLeast X (k+1) (markedCut X V w q) := by
  have proper := marked_proper X z U V t w move r q collar fit mark algebraic
  intro y hy
  have mem : Membership.mem (closure ({z} : Set X.left)) y := proper.1 hy
  have h : y < z := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr mem)) ?_
    intro le
    have eq := (Scheme.le_iff_specializes.mp le).antisymm (specializes_iff_mem_closure.mpr mem)
    have same : z = y := eq.eq.symm
    apply proper.2
    rw [same]
    exact hy
  rw [Nat.cast_add, Nat.cast_one, <- hz]
  exact Order.coheight_add_one_le h

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4200 in
include collar fit in
/-- The same algebraic cut kills all transition periods off the old
exclusion and this cut, in every positive even homological degree. -/
theorem marked_vanish (p : Nat) (hp : 0 < p) (A : Closeds X.left)
    (reach : outside X A <= Max.max V U) (v : AmbientClass X (2*p))
    (quiet : transitionOnly p U V (onUnion X p U V v)) :
    vanishesOff X p v (Max.max A (markedCut X V w q)) := by
  let Z := markedCut X V w q
  let D := Min.min V (outside X Z)
  let W := outside X (Max.max A Z)
  have take : W <= Max.max D U := by
    intro y hy
    have inA : Membership.mem (outside X A) y :=
      And.intro trivial (fun h => hy.2 (Or.inl h))
    have inZ : Membership.mem (outside X Z) y :=
      And.intro trivial (fun h => hy.2 (Or.inr h))
    exact Or.elim (reach inA) (fun h => Or.inl (And.intro h inZ)) Or.inr
  have safe (y : V) (hy : Membership.mem D y.val) (hw : w y = 0) : Not (q y = 0) :=
    fun eq => hy.2.2 (subset_closure (Exists.intro y (And.intro (And.intro hw eq) rfl)))
  intro x hx
  refine Exists.elim (LinearMap.mem_range.mp hx) fun d hd => ?_
  let dv : D <= V := inf_le_left
  let i : W <= Max.max V U := take.trans (sup_le_sup dv le_rfl)
  have eq : openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top)
      (openHomologyMap (2*p) i d) = x :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans hd
  have zero := circle_zero U V t w move r q collar fit p hp D W dv take safe
    (onUnion X p U V v) quiet d
  exact (congrArg (rationalPeriod X p v) eq.symm).trans zero

end
end LegendreTensor.Hodge
