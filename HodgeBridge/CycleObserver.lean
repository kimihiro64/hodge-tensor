/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import HodgeConjecture.Statement
import LegendreTensor.Mathlib.LinearAlgebra.DyadicClosure

/-!
# Dual formulation of rational cycle generation
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace LegendreTensor.Hodge
noncomputable section
/-- The base category of the upstream statement. -/
abbrev CycleBase := Over (Spec (CommRingCat.of Complex))

variable {V : Type} [AddCommGroup V] [Module Rat V] {I : Type}
    (H : Submodule Rat V) (U : I -> Prop) (c : forall i, U i -> V)

/-- Vanishing on individual generating vectors implies vanishing on H. -/
def annihilation : Prop :=
  forall f : LinearMap (RingHom.id Rat) V Rat,
    (forall i h, f (c i h) = 0) -> H <= LinearMap.ker f

/-- Linear separation, with dependent indexing of the individual generators. -/
theorem annihilation_iff :
    (H <= sSup {Submodule.span Rat {c i h} | (i : I) (h : U i)}) <-> annihilation H U c := by
  constructor
  next =>
    intro hh f hf
    apply le_trans hh
    refine sSup_le (fun S hS => ?_)
    refine Exists.elim hS (fun i hi => ?_)
    refine Exists.elim hi (fun t ht => ?_)
    subst S
    rw [Submodule.span_le]
    exact Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr (hf i t))
  next =>
    intro h x hx
    by_contra outside
    refine Exists.elim (Submodule.exists_le_ker_of_notMem outside) (fun f hf => ?_)
    apply hf.1
    apply LinearMap.mem_ker.mp
    refine h f (fun i t => ?_) hx
    apply LinearMap.mem_ker.mp
    apply hf.2
    refine (le_sSup (a := Submodule.span Rat {c i t}) ?_) ?_
    next =>
      refine Exists.intro i ?_
      refine Exists.intro t ?_
      rfl
    next => exact Submodule.subset_span (Set.mem_singleton _)

/-- No hypothesis about absolute classes or comparison data is needed for this test. -/
theorem hodge_iff_no_observer :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (q : Nat),
        annihilation (hodgeClasses Rat Y q)
          (fun z : Y.left => Order.coheight z = q)
          (fun z hz => cycleComponentSheafClass Y z hz) := by
  unfold HodgeConjecture algebraicCycleClassSpan
  simp only [annihilation_iff]

end
end LegendreTensor.Hodge
