/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenPeriodExt

/-!
# Restriction of the analytic comparison at a free sheaf
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase)

local macro "locZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Localization.SmallShiftedHom "mk\u2080")
local macro "locInverse" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Localization.SmallShiftedHom "mk\u2080Inv")
local macro "eqZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Localization.SmallShiftedHom "equiv_mk\u2080")
local macro "eqInverse" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Localization.SmallShiftedHom "equiv_mk\u2080Inv")
local macro "zeroLeft" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShiftedHom "mk\u2080_comp")
local macro "zeroRight" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShiftedHom "comp_mk\u2080")

/-- The degree zero free sheaf representing sections on U. -/
abbrev openSource (U : Opens (TopCat.of (ComplexPoint X))) :=
  (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).obj (openFree X U)

abbrev integralSource := DerivedCategory.Q.obj (constantIntegerSheafComplexInt X)

abbrev analyticTarget (K : AnalyticComplex X) (n : Int) :=
  (shiftFunctor (AnalyticDerived X) n).obj (DerivedCategory.Q.obj K)

def integerChange :=
  Localization.isoOfHom DerivedCategory.Q (analyticQuasiIsomorphisms X)
    (constantIntegerSheafComplexIntIsoSingleULift X).hom
    ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)

def rationalChange (n : Nat) :=
  (shiftFunctor (AnalyticDerived X) (n : Int)).mapIso
    (DerivedCategory.Q.mapIso (constantFieldSheafComplexIntIsoSingle Rat X))

def openArrow (U : Opens (TopCat.of (ComplexPoint X))) :
    Quiver.Hom (openSource X U) (integralSource X) :=
  CategoryStruct.comp
    ((DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map (openGenerator X U))
    (integerChange X).inv

local instance siteDerived (Y : CycleBase) :
    HasDerivedCategory (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) AddCommGrpCat.{0}) :=
  analyticHasDerivedCategory Y

private def sourceChange :=
  locInverse (0 : Int) rfl
    (constantIntegerSheafComplexIntIsoSingleULift X).hom
    (show analyticQuasiIsomorphisms X (constantIntegerSheafComplexIntIsoSingleULift X).hom from
      (HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance)

private def targetChange :=
  locZero (analyticQuasiIsomorphisms X) (0 : Int) rfl
    (constantFieldSheafComplexIntIsoSingle Rat X).hom

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4400 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 160000 in
private theorem comparison_arrow (n : Nat)
    (a : Hypercohomology X (constantFieldSheafComplexInt Rat X) n) :
    (hypercohomologyAddEquivConstantCohomology Rat X n a).hom =
      CategoryStruct.comp (CategoryStruct.comp (integerChange X).inv
        (derivedReading X _ n a)) (rationalChange X n).hom := by
  have h : (hypercohomologyAddEquivConstantCohomology Rat X n a).hom =
      Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (((sourceChange X).comp a (add_zero _)).comp (targetChange X) (zero_add _)) :=
    by
      show Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
        (Localization.SmallShiftedHom.chgUniv.{0}
          (((sourceChange X).comp a (add_zero _)).comp (targetChange X) (zero_add _))) = _
      exact Localization.SmallShiftedHom.equiv_chgUniv DerivedCategory.Q _
  rw [h]
  unfold sourceChange targetChange
  rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_comp,
    eqInverse, eqZero, zeroLeft, zeroRight]
  rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4400 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual comparison square on an open, retaining the two
isomorphisms used by the upstream hypercohomology convention. -/
theorem open_comparison (U : Opens (TopCat.of (ComplexPoint X))) (n : Nat)
    (a : Hypercohomology X (constantFieldSheafComplexInt Rat X) n) :
    (onOpenExt X U n (hypercohomologyAddEquivConstantCohomology Rat X n a)).hom =
      CategoryStruct.comp (CategoryStruct.comp (openArrow X U)
        (derivedReading X _ n a)) (rationalChange X n).hom := by
  unfold onOpenExt
  rw [<- Ext.singleFunctor_map_comp_hom, comparison_arrow]
  unfold openArrow
  simp only [Category.assoc]
  rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3800 in
theorem open_comparison_zero (U : Opens (TopCat.of (ComplexPoint X))) (n : Nat)
    (a : Hypercohomology X (constantFieldSheafComplexInt Rat X) n) :
    onOpenExt X U n (hypercohomologyAddEquivConstantCohomology Rat X n a) = 0 <->
      CategoryStruct.comp (openArrow X U) (derivedReading X _ n a) = 0 := by
  constructor
  next =>
    intro h
    apply (cancel_mono (rationalChange X n).hom).mp
    rw [<- open_comparison, h, Ext.zero_hom, zero_comp]
    rfl
  next =>
    intro h
    apply Ext.ext
    rw [open_comparison, h, zero_comp, Ext.zero_hom]
    rfl

end
end LegendreTensor.Hodge
