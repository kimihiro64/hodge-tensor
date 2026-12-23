/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import JointRepresentative

/-!
# One geometric reading and the rank of all its changes of representative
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
    (S : PatchOpen X) (b : PeriodDomain X p) (D : Closeds X.left)
    (E : Submodule Rat (patchTests X p S))

/-- The number of independent rational directions in which the
readings can vary with the representative of one fixed observer. -/
def adjustmentRank :=
  Module.finrank Rat (LinearMap.range (testAdjustment X p A S D E))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5100 in
/-- The unit equation consumes one direction in the same space.
This concerns the variation of the readings on the open. -/
theorem adjustment_saving [Module.Finite Rat E]
    (v : AmbientClass X (2*p)) (one : rationalPeriod X p v b = 1)
    (lift : Membership.mem (cutImage X p A S D) b)
    (unit : Membership.mem E (integrateArrow X p S (rationalArrow X p S v))) :
    adjustmentRank X p A S D E < Module.finrank Rat E := by
  refine Exists.elim lift fun d hd => ?_
  let u : E := Subtype.mk _ unit
  let atD := E.dualRestrict (Module.Dual.eval Rat _ (cutInside X p A S D d))
  have atCycle (c : OpenGroup (2*p) (cutOpen X A S D)) :
      u.val (cutInside X p A S D c) = rationalPeriod X p v (cutPush X p A S D c) := by
    refine (integrateArrow_global X p S v _).trans ?_
    exact congrArg (rationalPeriod X p v)
      (DFunLike.congr_fun (openHomologyMap_comp (2*p) (cutInclusion X A S D) le_top) c).symm
  have price : atD u = 1 := (atCycle d).trans ((congrArg (rationalPeriod X p v) hd).trans one)
  have strict : LinearMap.range (testAdjustment X p A S D E) < Top.top := by
    apply lt_of_le_not_ge le_top
    intro full
    refine Exists.elim (full (show Membership.mem (Top.top : Submodule Rat (Module.Dual Rat E))
      atD from Submodule.mem_top)) fun c hc => ?_
    have zero : cutPush X p A S D c.val = 0 := c.property
    have eq : u.val (cutInside X p A S D c.val) = atD u := DFunLike.congr_fun hc u
    have vanish := (atCycle c.val).trans
      ((congrArg (rationalPeriod X p v) zero).trans (map_zero (rationalPeriod X p v)))
    exact zero_ne_one (vanish.symm.trans (eq.trans price))
  have less := Submodule.finrank_lt_finrank_of_lt strict
  rw [finrank_top, Subspace.dual_finrank_eq] at less
  exact less

def testSpace {I : Type} (f : I -> EvenReading X p S) : Submodule Rat (patchTests X p S) :=
  Submodule.span Rat (Set.range (fun i => integrateArrow X p S (f i)))

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5300 in
theorem finite_readings {I : Type} [Fintype I] (f : I -> EvenReading X p S)
    (v : AmbientClass X (2*p)) (one : rationalPeriod X p v b = 1)
    (unit : Membership.mem (testSpace X p S f) (integrateArrow X p S (rationalArrow X p S v)))
    (mem : Membership.mem (allCuts X p A z S) b)
    (hd : stratumCut X z D) :
    let T := cutOpen X A S D
    let H := testSpace X p S f
    adjustmentRank X p A S D H < Module.finrank Rat H /\
    Module.finrank Rat H <= Fintype.card I /\
    forall L, calibrated X p A z S b L ->
      Exists fun d : OpenGroup (2*p) T => cutPush X p A S D d = b /\
        forall i, integrateArrow X p T
          (CategoryStruct.comp (openIn X (cutInclusion X A S D)) (f i)) d = L (f i) := by
  classical
  intro T H
  let u (i : I) := integrateArrow X p S (f i)
  have dim : Module.Finite Rat H := FiniteDimensional.span_of_finite Rat (Set.finite_range u)
  refine And.intro (adjustment_saving X p A S b D H v one (allCuts_le X p A z S hd mem) unit)
    (And.intro ?_ ?_)
  next =>
    exact (finrank_span_le_card (R := Rat) (Set.range u)).trans
      (by rw [Set.toFinset_card]; exact Fintype.card_range_le u)
  next =>
    intro L cal
    refine Exists.elim (joint_representative X p A z S b L D H mem cal hd)
      fun d h => Exists.intro d (And.intro h.1 ?_)
    intro i
    rw [integrateArrow_pull]
    refine (h.2 (u i) (Submodule.subset_span (Exists.intro i rfl))).trans ?_
    exact congrArg L ((integrateArrow X p S).symm_apply_apply (f i))

end
end LegendreTensor.Hodge
