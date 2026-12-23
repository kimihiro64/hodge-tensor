/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ArrowEvaluation

/-!
# Realizing a finite space of readings on one actual homology class
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (A : Closeds X.left) (z : X.left)
    (S : PatchOpen X) (b : PeriodDomain X p)
    (L : AddMonoidHom (EvenReading X p S) Rat) (D : Closeds X.left)

theorem cutInclusion : cutOpen X A S D <= S := inf_le_left

abbrev cutPush :=
  openHomologyMap (2*p) (le_top : cutOpen X A S D <= Top.top)

abbrev cutInside :=
  openHomologyMap (2*p) (cutInclusion X A S D)

abbrev patchTests := Module.Dual Rat (OpenGroup (2*p) S)

def requested : Module.Dual Rat (patchTests X p S) :=
  (L.comp (integrateArrow X p S).symm.toAddMonoidHom).toRatLinearMap

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5400 in
/-- An equation on the readings which is unchanged by every
change of representative is already forced by calibration. -/
theorem fixed_test (cal : calibrated X p A z S b L) (hd : stratumCut X z D)
    (d : OpenGroup (2*p) (cutOpen X A S D)) (lift : cutPush X p A S D d = b)
    (u : patchTests X p S)
    (kills : forall c, cutPush X p A S D c = 0 -> u (cutInside X p A S D c) = 0) :
    requested X p S L u = u (cutInside X p A S D d) := by
  let T := cutOpen X A S D
  let f := (integrateArrow X p S).symm u
  have h : Membership.mem (LinearMap.range (cutPush X p A S D).dualMap)
      (u.comp (cutInside X p A S D)) := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).mpr kills
  refine Exists.elim h fun a ha =>
    Exists.elim ((periodEquiv X (2*p)).surjective a) fun v hv => ?_
  have val (c : OpenGroup (2*p) T) :
      rationalPeriod X p v (cutPush X p A S D c) = u (cutInside X p A S D c) :=
    (DFunLike.congr_fun hv _).trans (DFunLike.congr_fun ha c)
  have rep : representsAfter X p A z S f v := by
    refine Exists.intro D (And.intro hd ?_)
    apply (integrateArrow X p T).injective
    apply LinearMap.ext
    intro c
    let i := cutInclusion X A S D
    refine (integrateArrow_pull X p S i f c).trans ?_
    refine (DFunLike.congr_fun ((integrateArrow X p S).apply_symm_apply u)
      (cutInside X p A S D c)).trans ?_
    exact (val c).symm.trans (integrateArrow_global X p T v c).symm
  exact (cal f v rep).trans ((congrArg (rationalPeriod X p v) lift.symm).trans (val d))

variable (E : Submodule Rat (patchTests X p S))

/-- The space of all adjustments that leave the ambient observer fixed. -/
def testAdjustment : LinearMap (RingHom.id Rat)
    (LinearMap.ker (cutPush X p A S D)) (Module.Dual Rat E) :=
  E.dualRestrict.comp ((Module.Dual.eval Rat _).comp
    ((cutInside X p A S D).comp (LinearMap.ker (cutPush X p A S D)).subtype))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5200 in
theorem solve_adjustment [Module.Finite Rat E]
    (cal : calibrated X p A z S b L) (hd : stratumCut X z D)
    (d : OpenGroup (2*p) (cutOpen X A S D)) (lift : cutPush X p A S D d = b) :
    Membership.mem (LinearMap.range (testAdjustment X p A S D E))
      (E.dualRestrict (requested X p S L -
        Module.Dual.eval Rat _ (cutInside X p A S D d))) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro g hg
  refine Exists.elim ((Module.evalEquiv Rat E).surjective g) fun u hu => ?_
  subst g
  change requested X p S L u.val - u.val (cutInside X p A S D d) = 0
  refine sub_eq_zero.mpr (fixed_test X p A z S b L D cal hd d lift u.val ?_)
  intro c hc
  let x : LinearMap.ker (cutPush X p A S D) := Subtype.mk c hc
  exact (Submodule.mem_dualAnnihilator _).mp hg _ (Exists.intro x rfl)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5200 in
/-- No finite dimensionality of the homology of the open is needed. -/
theorem joint_representative [Module.Finite Rat E]
    (mem : Membership.mem (allCuts X p A z S) b)
    (cal : calibrated X p A z S b L) (hd : stratumCut X z D) :
    Exists fun d : OpenGroup (2*p) (cutOpen X A S D) =>
      cutPush X p A S D d = b /\
      forall u, Membership.mem E u ->
        u (cutInside X p A S D d) = requested X p S L u := by
  refine Exists.elim (allCuts_le X p A z S hd mem) fun d lift =>
    Exists.elim (solve_adjustment X p A z S b L D E cal hd d lift)
      fun c hc => Exists.intro (d+c.val) (And.intro ?_ ?_)
  next =>
    have zero : cutPush X p A S D c.val = 0 := c.property
    rw [map_add, zero, add_zero]
    exact lift
  next =>
    intro u hu
    have eq : u (cutInside X p A S D c.val) =
        requested X p S L u - u (cutInside X p A S D d) :=
      DFunLike.congr_fun hc (Subtype.mk u hu)
    rw [map_add, map_add, eq, add_comm, sub_add_cancel]

end
end LegendreTensor.Hodge
