/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.Filtration
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Exactness for the hypercohomology used in the rational comparison
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex)))

abbrev AnalyticComplex := CochainComplex (AnalyticAdditiveSheaf.{0} X) Int

local macro "zeroComposition" : term =>
  return Lean.mkIdent (Lean.Name.str `ShiftedHom "comp_mk\u2080")
local macro "equivZeroMap" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Localization.SmallShiftedHom "equiv_mk\u2080")
local macro "triExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "coyoneda_exact\u2082")

/-- Interpret the small shifted Hom in the analytic derived category. -/
def derivedReading (K : AnalyticComplex X) (n : Int) :
    Equiv (Hypercohomology X K n)
      (ShiftedHom (DerivedCategory.Q.obj (constantIntegerSheafComplexInt X))
        (DerivedCategory.Q.obj K) n) :=
  Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q

theorem derivedReading_map {K L : AnalyticComplex X} (f : Quiver.Hom K L) (n : Int)
    (a : Hypercohomology X K n) :
    derivedReading X L n (hypercohomologyMap X f n a) =
      CategoryStruct.comp (derivedReading X K n a)
        ((shiftFunctor _ n).map (DerivedCategory.Q.map f)) := by
  unfold derivedReading hypercohomologyMap
  dsimp
  rw [Localization.SmallShiftedHom.equiv_comp,
    equivZeroMap, zeroComposition]

local macro "objOne" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2081")
local macro "objTwo" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2082")
local macro "morOne" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2081")
local macro "morTwo" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2082")

abbrev AnalyticDerived := DerivedCategory (AnalyticAdditiveSheaf.{0} X)

abbrev FromConstant (Y : AnalyticDerived X) (n : Int) :=
  ShiftedHom (DerivedCategory.Q.obj (constantIntegerSheafComplexInt X)) Y n

/-- A lift along a distinguished triangle with the same source and shift.
Move the sign to the lift before returning the unsigned arrow. -/
theorem shifted_lift (T : Triangle (AnalyticDerived X))
    (mem : Membership.mem (distTriang (AnalyticDerived X)) T)
    (n : Int) (a : FromConstant X (objTwo T) n)
    (kill : CategoryStruct.comp a ((shiftFunctor _ n).map (morTwo T)) = 0) :
    Exists fun v : FromConstant X (objOne T) n =>
      CategoryStruct.comp v ((shiftFunctor _ n).map (morOne T)) = a := by
  have mem' := Pretriangulated.Triangle.shift_distinguished T mem n
  refine Exists.elim (triExact _ mem' a ?_) fun v hv => ?_
  next =>
    change CategoryStruct.comp a
      (HSMul.hSMul (Int.negOnePow n) ((shiftFunctor _ n).map (morTwo T))) = 0
    rw [Linear.comp_units_smul, kill, smul_zero]
  next =>
    let u : FromConstant X (objOne T) n := v
    refine Exists.intro (HSMul.hSMul (Int.negOnePow n) u) ?_
    change a = CategoryStruct.comp u
      (HSMul.hSMul (Int.negOnePow n) ((shiftFunctor _ n).map (morOne T))) at hv
    rw [Linear.comp_units_smul] at hv
    rw [Linear.units_smul_comp]
    exact hv.symm

/-- Exactness at the middle term for the small hypercohomology groups. -/
theorem hyper_exact {K L M : AnalyticComplex X} (f : Quiver.Hom K L) (g : Quiver.Hom L M)
    {fg : CategoryStruct.comp f g = 0} (h : (ShortComplex.mk f g fg).ShortExact)
    (n : Int) (a : Hypercohomology X L n)
    (zero : hypercohomologyMap X g n a = 0) :
    Exists fun b => hypercohomologyMap X f n b = a := by
  let T := DerivedCategory.triangleOfSES h
  have mem := DerivedCategory.triangleOfSES_distinguished h
  have killed := (derivedReading_map X g n a).symm.trans
    ((congrArg (derivedReading X M n) zero).trans (hypercohomologyEquiv_zero X M n))
  refine Exists.elim (shifted_lift X T mem n (derivedReading X L n a) killed) fun v hv => ?_
  refine Exists.elim ((derivedReading X K n).surjective v) fun b hb => Exists.intro b ?_
  apply (derivedReading X L n).injective
  rw [derivedReading_map, hb]
  exact hv

local macro "triZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated
    "comp_distTriang_mor_zero\u2081\u2082")

/-- A hypercohomology class maps to zero precisely when it is the
first projection of a class on the actual mapping cocone. -/
theorem hyper_fiber_iff {K L : AnalyticComplex X} (g : Quiver.Hom K L)
    (n : Int) (a : Hypercohomology X K n) :
    hypercohomologyMap X g n a = 0 <->
      Exists fun b => hypercohomologyMap X (CochainComplex.mappingCocone.fst g) n b = a := by
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle g)
  have mem := DerivedCategory.mappingCocone_triangle_distinguished g
  let W := CochainComplex.mappingCocone g
  let f := CochainComplex.mappingCocone.fst g
  constructor
  next =>
    intro zero
    have killed := (derivedReading_map X g n a).symm.trans
      ((congrArg (derivedReading X L n) zero).trans (hypercohomologyEquiv_zero X L n))
    refine Exists.elim (shifted_lift X T mem n (derivedReading X K n a) killed)
      fun v hv => ?_
    refine Exists.elim ((derivedReading X W n).surjective v) fun b hb => Exists.intro b ?_
    apply (derivedReading X K n).injective
    rw [derivedReading_map, hb]
    exact hv
  next =>
    intro lifted
    refine Exists.elim lifted fun b hb => ?_
    have zero : CategoryStruct.comp (DerivedCategory.Q.map f) (DerivedCategory.Q.map g) = 0 :=
      triZero T mem
    apply (derivedReading X L n).injective
    rw [<- hb, derivedReading_map, derivedReading_map]
    change CategoryStruct.comp (CategoryStruct.comp (derivedReading X W n b)
      ((shiftFunctor _ n).map (DerivedCategory.Q.map f)))
      ((shiftFunctor _ n).map (DerivedCategory.Q.map g)) = _
    rw [Category.assoc, <- CategoryTheory.Functor.map_comp, zero,
      CategoryTheory.Functor.map_zero, comp_zero]
    exact (hypercohomologyEquiv_zero X L n).symm

end
end LegendreTensor.Hodge
