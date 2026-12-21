/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import HodgeConjecture.Statement
import LegendreTensor.Mathlib.LinearAlgebra.DyadicLabels

/-!
# A finite comparison formulation of the rational Hodge conjecture

A test uses finitely many individual component classes even when no
enumeration of the variety's subvarieties is supplied. The label length
and the selected components can depend on both error budgets.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace LegendreTensor.Hodge

noncomputable section

variable {V : Type} [AddCommGroup V] [Module Rat V] {J : Type}
    (H : Submodule Rat V) (U : J -> Prop) (c : forall j, U j -> V)

/-- Each test uses a finite set of indices. The error directions must be
chosen once per class, before any label length or budget. -/
def finiteComparisons : Prop :=
  forall x, Membership.mem H x ->
    Exists fun m : Nat => Exists fun g : Fin m -> V =>
    forall B d : Nat, Exists fun F : Finset (Subtype U) => Exists fun t : Nat =>
      (Submodule.span Rat (Set.image (fun j : Subtype U => c j.val j.property)
        (F : Set (Subtype U)))).HasLabelSaving x g B d t

/-- Replace a supremum of individual lines by a single comparison search. -/
theorem finiteComparisons_iff :
    H <= sSup {Submodule.span Rat {c j h} | (j : J) (h : U j)} <->
      finiteComparisons H U c := by
  let f : Subtype U -> V := fun j => c j.val j.property
  have eq : sSup {Submodule.span Rat {c j h} | (j : J) (h : U j)} =
      Submodule.span Rat (Set.range f) := by
    apply le_antisymm
    next =>
      refine sSup_le (fun S hS => ?_)
      refine Exists.elim hS (fun j hj => ?_)
      refine Exists.elim hj (fun h eq => ?_)
      subst S
      apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr (Set.mem_range_self (f := f) (Subtype.mk j h))
    next =>
      apply Submodule.span_le.mpr
      intro y hy
      refine Exists.elim hy (fun j hj => ?_)
      subst y
      refine (le_sSup (a := Submodule.span Rat {f j}) ?_) ?_
      next =>
        refine Exists.intro j.val ?_
        refine Exists.intro j.property ?_
        rfl
      next => exact Submodule.subset_span (Set.mem_singleton _)
  rw [eq]
  constructor
  next =>
    intro hit x hx
    refine Exists.intro 0 (Exists.intro (fun _ => 0) ?_)
    exact (Submodule.mem_span_iff_label_saving f x _).mp (hit hx)
  next =>
    intro h x hx
    refine Exists.elim (h x hx) (fun m hm => ?_)
    exact Exists.elim hm (fun g hg => (Submodule.mem_span_iff_label_saving f x g).mpr hg)

-- Checking the sheaf cohomology instances exceeds the ordinary budget in this context.
set_option maxHeartbeats 1550000 in
/-- An unconditional equivalence on the original upstream proposition.
Producing the comparisons for all varieties is the remaining problem. -/
theorem hodge_iff_finite_comparisons :
    HodgeConjecture <->
      forall (Y : Over (Spec (CommRingCat.of Complex)))
        [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (q : Nat),
        finiteComparisons (hodgeClasses Rat Y q)
          (fun z : Y.left => Order.coheight z = q)
          (fun z hz => cycleComponentSheafClass Y z hz) := by
  unfold HodgeConjecture algebraicCycleClassSpan
  simp only [finiteComparisons_iff]

end

end LegendreTensor.Hodge
