/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TransitionLoci

/-!
# The least algebraic deletion computed from the two transition loci
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (v : hodgeClasses Rat X p)
    (s t : FilteredSource X p) (U : Opens (TopCat.of (ComplexPoint X)))
    (A : Closeds X.left) (z : X.left)

def locusClosure (S : Set (ComplexPoint X)) : Closeds X.left :=
  Closeds.mk (closure (Set.image (Point.underlying (X := X)) S)) isClosed_closure

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem locusClosure_le (S : Set (ComplexPoint X)) (D : Closeds X.left) :
    locusClosure X S <= D <->
      forall y, Membership.mem S y ->
        Membership.mem (D : Set X.left) (Point.underlying (X := X) y) := by
  constructor
  next =>
    intro h y hy
    exact h (subset_closure (Set.mem_image_of_mem _ hy))
  next =>
    intro h
    refine closure_minimal ?_ D.isClosed
    intro x hx
    refine Exists.elim hx fun y hy => ?_
    rw [<- hy.2]
    exact h y hy.1

/-- No algebraic deletion or choice of reduced representative is supplied. -/
def transitionSupport : Closeds X.left :=
  Max.max (locusClosure X (lowerFailure X p s U A)) (locusClosure X (residueLocus X p U A))

variable (pair : filteredPair X p v s t) (maximal : maximalQuiet X p v.val A z U)

include hp pair maximal in
theorem transitionSupport_le (D : Closeds X.left) :
    transitionSupport X p s U A <= D <-> outside X (Max.max A D) <= U := by
  have eq := transition_loci X p hp s U A v t z pair maximal
  unfold transitionSupport
  rw [sup_le_iff, locusClosure_le, locusClosure_le]
  constructor
  next =>
    intro h y hy
    by_contra no
    have mem : Membership.mem (exceptionSet X A U) y :=
      And.intro (And.intro trivial (fun m => hy.2 (Or.inl m))) no
    rw [eq] at mem
    exact hy.2 (Or.inr (Or.elim mem (h.1 y) (h.2 y)))
  next =>
    intro h
    have sub (y : ComplexPoint X) (m : Membership.mem (exceptionSet X A U) y) :
        Membership.mem (D : Set X.left) (Point.underlying (X := X) y) := by
      by_contra no
      exact m.2 (h (And.intro trivial (fun i => Or.elim i m.1.2 no)))
    rw [eq] at sub
    exact And.intro (fun y m => sub y (Or.inl m)) (fun y m => sub y (Or.inr m))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem proper_depth (D : Closeds X.left) (sub : D <= pointClosed X z)
    (avoid : Not (Membership.mem (D : Set X.left) z))
    (k : Nat) (hz : Order.coheight z = k) : codimAtLeast X (k+1) D := by
  intro y hy
  have mem : Membership.mem (closure ({z} : Set X.left)) y := sub hy
  have h : y < z := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr mem)) ?_
    intro le
    have same := (Scheme.le_iff_specializes.mp le).antisymm
      (specializes_iff_mem_closure.mpr mem)
    apply avoid
    have e : z = y := same.eq.symm
    rw [e]
    exact hy
  rw [Nat.cast_add, Nat.cast_one, <- hz]
  exact Order.coheight_add_one_le h

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
include hp pair maximal in
/-- The rank gain holds even if the deletion fills the stratum.
Avoiding its generic point is needed for the extra codimension. -/
theorem transition_drop (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v.val (patchPush X p A u) = 1) :
    let D := transitionSupport X p s U A
    D <= pointClosed X z /\
    vanishesOff X p v.val (Max.max A D) /\
    Module.finrank Rat (outsideImage X p (Max.max A D)) <
      Module.finrank Rat (outsideImage X p A) /\
    (Not (Membership.mem (D : Set X.left) z) ->
      codimAtLeast X (k+1) D /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x)) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let D := transitionSupport X p s U A
  have least := transitionSupport_le X p hp v s t U A z pair maximal
  have sub : D <= pointClosed X z := (least _).mpr maximal.1
  have reach : outside X (Max.max A D) <= U := (least D).mp le_rfl
  have zero : vanishesOff X p v.val (Max.max A D) := by
    intro b hb
    refine Exists.elim hb fun d hd => ?_
    rw [<- hd]
    exact quietOn.shrink X p v.val maximal.2.2.1 reach d
  let x := patchPush X p A u
  have no : Not (Membership.mem (outsideImage X p (Max.max A D)) x) :=
    fun h => one_ne_zero (unit.symm.trans (zero _ h))
  have strict : outsideImage X p (Max.max A D) < outsideImage X p A :=
    lt_of_le_not_ge (outsideImage_anti X p le_sup_left)
      (fun back => no (back (show Membership.mem (outsideImage X p A) x from Exists.intro u rfl)))
  refine And.intro sub (And.intro zero (And.intro
    (Submodule.finrank_lt_finrank_of_lt strict) ?_))
  intro avoid
  have depth := proper_depth X z D sub avoid k hz
  refine And.intro depth ?_
  intro last
  have deep := weaken_depth X last.ge depth
  have block : Not (representedIn (2*p) (outside X D) Top.top x) := by
    intro lift
    refine Exists.elim ((refine_iff_image X p A D deep u).mpr lift.choose_spec)
      fun i hi => Exists.elim hi fun d h => no (Exists.intro d ?_)
    exact (patchPush_refine X p le_sup_left d).symm.trans (congrArg (patchPush X p A) h)
  refine Exists.elim (detect_inside X p D deep x block) fun y hy =>
    Exists.elim hy.2 fun h hit => ?_
  have pay := (price_component X p x y h hit).2
  exact Exists.intro y (And.intro hy.1 (Exists.intro h (And.intro hit
    (And.intro pay (scalarRepair.saving X p x pay)))))

end
end LegendreTensor.Hodge
