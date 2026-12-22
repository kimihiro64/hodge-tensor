/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ThinCarrier

/-!
# Glue different algebraic cuts around the analytic exception
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (U : Opens (TopCat.of (ComplexPoint X)))

/-- Every analytic neighborhood at x meets the exception away from
every closed set missing the generic point of the stratum. The
point x itself may be a limit point in the old omission A. -/
def fullGerm (x : ComplexPoint X) : Prop :=
  forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
    forall D : Closeds X.left, Not (Membership.mem (D : Set X.left) z) ->
      Exists fun y : ComplexPoint X => Membership.mem N y /\
        Membership.mem (exceptionSet X A U) y /\
        Not (Membership.mem (D : Set X.left) (Point.underlying (X := X) y))

set_option maxHeartbeats 1400000 in
private theorem glue_cuts (small : forall x, Not (fullGerm X A z U x)) :
    Exists fun D : Closeds X.left => Not (Membership.mem (D : Set X.left) z) /\
      forall y, Membership.mem (exceptionSet X A U) y ->
        Membership.mem (D : Set X.left) (Point.underlying (X := X) y) := by
  classical
  have localCut (x : ComplexPoint X) :
      Exists fun N : Opens (TopCat.of (ComplexPoint X)) => Membership.mem N x /\
        Exists fun D : Closeds X.left => Not (Membership.mem (D : Set X.left) z) /\
          forall y, Membership.mem N y -> Membership.mem (exceptionSet X A U) y ->
            Membership.mem (D : Set X.left) (Point.underlying (X := X) y) := by
    by_contra! bad
    apply small x
    intro N hn D hd
    refine Exists.elim (bad N hn D hd) fun y hy => Exists.intro y ?_
    exact hy
  let N (x : ComplexPoint X) := (localCut x).choose
  let C (x : ComplexPoint X) := (localCut x).choose_spec.2.choose
  have cover : Set.univ <= Set.iUnion (fun x => (N x : Set (ComplexPoint X))) :=
    fun y _ => Set.mem_iUnion.mpr (Exists.intro y (localCut y).choose_spec.1)
  refine Exists.elim (isCompact_univ.elim_finite_subcover _ (fun x => (N x).isOpen) cover)
    fun t ht => Exists.intro (t.sup C) (And.intro ?_ ?_)
  next =>
    have avoid (s : Finset (ComplexPoint X)) :
        Not (Membership.mem ((s.sup C : Closeds X.left) : Set X.left) z) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sup_empty]; exact fun e => e
      | @insert x s hx ih =>
        rw [Finset.sup_insert]
        exact fun h => Or.elim h (localCut x).choose_spec.2.choose_spec.1 ih
    exact avoid t
  next =>
    intro y hy
    refine Exists.elim (Set.mem_iUnion.mp (ht (Set.mem_univ y))) fun x hx =>
      Exists.elim (Set.mem_iUnion.mp hx) fun i hi => ?_
    have le : C x <= t.sup C := Finset.le_sup i
    exact le ((localCut x).choose_spec.2.choose_spec.2 y hi hy)

variable (k : Nat) (hz : Order.coheight z = k) (maximal : maximalQuiet X p v A z U)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4800 in
include maximal hz unit in
/-- The local cuts may vary with the point. Their finite union
inside the stratum supports the class modulo A and removes the
original observer, including on a noncompact complement. -/
theorem carrier_drop (small : forall x, Not (fullGerm X A z U x)) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  refine Exists.elim (glue_cuts X A z U small) fun C hc => ?_
  let D := Min.min (pointClosed X z) C
  have sub : D <= pointClosed X z := inf_le_left
  have depth : codimAtLeast X (k+1) D := by
    intro y hy
    have mem : Membership.mem (closure ({z} : Set X.left)) y := sub hy
    have h : y < z := by
      refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
        (specializes_iff_mem_closure.mpr mem)) ?_
      intro le
      have same := (Scheme.le_iff_specializes.mp le).antisymm
        (specializes_iff_mem_closure.mpr mem)
      apply hc.1
      have e : z = y := same.eq.symm
      rw [e]
      exact hy.2
    rw [Nat.cast_add, Nat.cast_one, <- hz]
    exact Order.coheight_add_one_le h
  have reach : outside X (Max.max A D) <= U := by
    intro y hy
    by_contra no
    have mem : Membership.mem (exceptionSet X A U) y :=
      And.intro (And.intro trivial (fun h => hy.2 (Or.inl h))) no
    exact hy.2 (Or.inr (And.intro (exception_inside X p v A z U maximal y mem) (hc.2 y mem)))
  have zero : vanishesOff X p v (Max.max A D) := by
    intro b hb
    refine Exists.elim hb fun d hd => ?_
    rw [<- hd]
    exact quietOn.shrink X p v maximal.2.2.1 reach d
  let x := patchPush X p A u
  have no : Not (Membership.mem (outsideImage X p (Max.max A D)) x) :=
    fun h => one_ne_zero (unit.symm.trans (zero _ h))
  have strict : outsideImage X p (Max.max A D) < outsideImage X p A :=
    lt_of_le_not_ge (outsideImage_anti X p le_sup_left)
      (fun back => no (back (show Membership.mem (outsideImage X p A) x from Exists.intro u rfl)))
  refine Exists.intro D (And.intro sub (And.intro depth (And.intro zero (And.intro
    (Submodule.finrank_lt_finrank_of_lt strict) ?_))))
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
