/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PatchEvaluation

/-!
# Integrating the actual derived arrow on an open
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory siteDerived
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) (p : Nat) (S : PatchOpen X)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
def readingExt : AddEquiv (EvenReading X p S)
    (Ext.{0} (openFree X S) (constantRat X) (2*p)) := by
  exact (isoHomCongrAddEquiv (Iso.refl (openSource X S)) (rationalChange X (2*p))).trans
    (Ext.homAddEquiv (X := openFree X S) (Y := constantRat X) (n := 2*p)).symm

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5300 in
theorem readingExt_hom (f : EvenReading X p S) :
    (readingExt X p S f).hom =
      CategoryStruct.comp f (rationalChange X (2*p)).hom := by
  let a := isoHomCongrAddEquiv (Iso.refl (openSource X S)) (rationalChange X (2*p))
  let e := Ext.homAddEquiv (X := openFree X S) (Y := constantRat X) (n := 2*p)
  exact (e.apply_symm_apply (a f)).trans
    (Category.id_comp (CategoryStruct.comp f (rationalChange X (2*p)).hom))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5300 in
set_option backward.isDefEq.respectTransparency false in
theorem readingExt_pull {T : PatchOpen X} (i : T <= S) (f : EvenReading X p S) :
    readingExt X p T (CategoryStruct.comp (openIn X i) f) =
      patchPull X i (2*p) (readingExt X p S f) := by
  apply (Ext.homAddEquiv (X := openFree X T) (Y := constantRat X) (n := 2*p)).injective
  refine (readingExt_hom X p T (CategoryStruct.comp (openIn X i) f)).trans ?_
  refine (Category.assoc (openIn X i) f (rationalChange X (2*p)).hom).trans ?_
  refine (congrArg (CategoryStruct.comp (openIn X i)) (readingExt_hom X p S f).symm).trans ?_
  exact Ext.singleFunctor_map_comp_hom ((siteFree X).map (homOfLE i)) (readingExt X p S f)

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

def integrateArrow : AddEquiv (EvenReading X p S) (Module.Dual Rat (OpenGroup (2*p) S)) :=
  (readingExt X p S).trans (patchPeriods X S (2*p))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5200 in
theorem integrateArrow_pull {T : PatchOpen X} (i : T <= S)
    (f : EvenReading X p S) (d : OpenGroup (2*p) T) :
    integrateArrow X p T (CategoryStruct.comp (openIn X i) f) d =
      integrateArrow X p S f (openHomologyMap (2*p) i d) := by
  unfold integrateArrow
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, readingExt_pull]
  exact patchPeriods_natural X i (2*p) (readingExt X p S f) d

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5300 in
theorem integrateArrow_global (v : AmbientClass X (2*p)) (d : OpenGroup (2*p) S) :
    integrateArrow X p S (rationalArrow X p S v) d =
      rationalPeriod X p v (openHomologyMap (2*p) le_top d) := by
  have eq : readingExt X p S (rationalArrow X p S v) = onOpenExt X S (2*p) v := by
    apply (Ext.homAddEquiv (X := openFree X S) (Y := constantRat X) (n := 2*p)).injective
    exact (readingExt_hom X p S _).trans (rationalArrow_ext X p S v)
  unfold integrateArrow
  rw [AddEquiv.trans_apply, eq]
  exact patchPeriods_ambient X S (2*p) v d

end
end LegendreTensor.Hodge
