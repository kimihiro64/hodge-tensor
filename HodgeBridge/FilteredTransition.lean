/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PrimitiveBand

/-!
# Filtered holomorphic lifts of the actual odd transition
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] (p : Nat)

local macro "legA" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2081")
local macro "legB" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2082")
local macro "legC" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2083")
local macro "vertexA" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2081")
local macro "vertexB" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2082")
local macro "vertexC" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2083")
local macro "triMiddle" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "coyoneda_exact\u2082")
local macro "singleZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CochainComplex "single\u2080")

omit [IsIntegral X.left] [Smooth X.hom] in
private theorem retractComplex :
    Exists fun b : Quiver.Hom (constantComplexSheafComplexInt X)
      (constantFieldSheafComplexInt Rat X) =>
    CategoryStruct.comp (fieldToComplexConstantSheafComplexInt Rat X) b =
      CategoryStruct.id _ := by
  let F := Algebra.linearMap Rat Complex
  have inj : Function.Injective F := (algebraMap Rat Complex).injective
  refine Exists.elim (F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj))
    fun R hR => ?_
  let a := AddCommGrpCat.ofHom (algebraMap Rat Complex).toAddMonoidHom
  let b := AddCommGrpCat.ofHom R.toAddMonoidHom
  have ab : CategoryStruct.comp a b = CategoryStruct.id _ := by
    apply AddCommGrpCat.ext
    intro t
    exact DFunLike.congr_fun hR t
  let T := TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))
  let S := singleZero (AnalyticAdditiveSheaf X)
  let e := ComplexShape.embeddingUpNat
  let r := HomologicalComplex.extendMap (S.map (T.map b)) e
  have eq : CategoryStruct.comp (fieldToComplexConstantSheafComplexInt Rat X) r =
      CategoryStruct.id _ := by
    have c : CategoryStruct.comp (T.map a) (T.map b) = CategoryStruct.id _ := by
      rw [<- T.map_comp, ab, T.map_id]
    have d := (S.map_comp (T.map a) (T.map b)).symm.trans
      ((congrArg (fun z => S.map z) c).trans (S.map_id _))
    exact (HomologicalComplex.extendMap_comp (S.map (T.map a)) (S.map (T.map b)) e).symm.trans
      ((congrArg (fun z => HomologicalComplex.extendMap z e) d).trans
        (HomologicalComplex.extendMap_id _ e))
  exact Exists.intro r eq

/-- Keep the order of the two shifts from the comparison triangle. -/
def oddFunctor : CategoryTheory.Functor (AnalyticComplex X) (AnalyticDerived X) :=
  CategoryTheory.Functor.comp DerivedCategory.Q
    (CategoryTheory.Functor.comp (shiftFunctor _ ((2*p : Nat) : Int))
      (shiftFunctor _ (-1 : Int)))

abbrev oddComparison := (oddFunctor X p).map (fieldToHolomorphicDeRhamComplexInt Rat X)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5400 in
/-- A single retraction in the derived category works with every
open and every cover, without any compactness assertion. -/
theorem odd_retraction :
    Exists fun b : Quiver.Hom ((oddFunctor X p).obj (holomorphicDeRhamComplexInt X))
      ((oddFunctor X p).obj (constantFieldSheafComplexInt Rat X)) =>
      CategoryStruct.comp (oddComparison X p) b = CategoryStruct.id _ := by
  refine Exists.elim (retractComplex X) fun r hr => ?_
  let F := oddFunctor X p
  let c := constantsToHolomorphicDeRhamComplexInt X
  have hc : IsIso (DerivedCategory.Q.map c) := by
    unfold c
    infer_instance
  have iso : IsIso (F.map c) := by
    let S := shiftFunctor (AnalyticDerived X) ((2*p : Nat) : Int)
    let T := shiftFunctor (AnalyticDerived X) (-1 : Int)
    change IsIso (T.map (S.map (DerivedCategory.Q.map c)))
    infer_instance
  refine Exists.intro (CategoryStruct.comp (inv (F.map c)) (F.map r)) ?_
  change CategoryStruct.comp (F.map (CategoryStruct.comp
    (fieldToComplexConstantSheafComplexInt Rat X) c)) _ = _
  rw [F.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, <- F.map_comp, hr, F.map_id]

private theorem evenSign :
    Int.negOnePow ((2*p : Nat) : Int) = 1 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Int.negOnePow_two_mul]

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
/-- Remove the shift isomorphisms from the actual zero comparison. -/
theorem odd_killed (u : OverlapInput X p hp U V)
    (kill : CategoryStruct.comp u (legA (primitiveTriangle X p hp).invRotate) = 0) :
    CategoryStruct.comp u ((oddFunctor X p).map (compareLow X p)) = 0 := by
  let n : Int := ((2*p : Nat) : Int)
  let T := DerivedCategory.triangleOfSES (reduced_exact X p hp)
  let P := primitiveTriangle X p hp
  let F := shiftFunctor (AnalyticDerived X) n
  let G := shiftFunctor (AnalyticDerived X) (-1 : Int)
  let i := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv.app (vertexC T.invRotate)
  let j := (shiftFunctorComm (AnalyticDerived X) (1 : Int) n).hom.app
    (vertexA T.invRotate.invRotate)
  let k := (shiftEquiv (AnalyticDerived X) (1 : Int)).unitIso.inv.app (vertexA P)
  let f := DerivedCategory.Q.map (compareLow X p)
  have step : legC P = CategoryStruct.comp (F.map (CategoryStruct.comp f i)) j := by
    change HSMul.hSMul (Int.negOnePow n)
      (CategoryStruct.comp (F.map (CategoryStruct.comp f i)) j) = _
    rw [show Int.negOnePow n = 1 from evenSign p, one_smul]
  change CategoryStruct.comp u (-(CategoryStruct.comp (G.map (legC P)) k)) = 0 at kill
  change CategoryStruct.comp u (G.map (F.map f)) = 0
  apply (cancel_mono (G.map (F.map i))).mp
  apply (cancel_mono (G.map j)).mp
  apply (cancel_mono k).mp
  rw [step, F.map_comp, G.map_comp, G.map_comp,
    Preadditive.comp_neg, neg_eq_zero] at kill
  simpa only [Category.assoc, zero_comp] using kill

abbrev OddForms := (oddFunctor X p).obj (holomorphicDeRhamComplexInt X)
abbrev OddFiltered := (oddFunctor X p).obj (hodgeFilteredDeRhamComplex X p)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- This uses exactness on the intersection itself. -/
theorem lift_odd_forms (a : Quiver.Hom (openSource X (Min.min U V)) (OddForms X p))
    (kill : CategoryStruct.comp a ((oddFunctor X p).map (lowerProjection X p)) = 0) :
    Exists fun w : Quiver.Hom (openSource X (Min.min U V)) (OddFiltered X p) =>
      CategoryStruct.comp w ((oddFunctor X p).map (hodgeFilteredDeRhamInclusion X p)) = a := by
  let n : Int := ((2*p : Nat) : Int)
  let T := DerivedCategory.triangleOfSES (lower_exact X p)
  let P := (shiftFunctor (Triangle (AnalyticDerived X)) n).obj T
  let R := (shiftFunctor (Triangle (AnalyticDerived X)) (-1 : Int)).obj P
  let F := shiftFunctor (AnalyticDerived X) n
  let G := shiftFunctor (AnalyticDerived X) (-1 : Int)
  let t := Int.negOnePow (-1)
  have mem := DerivedCategory.triangleOfSES_distinguished (lower_exact X p)
  have good := Triangle.shift_distinguished _ (Triangle.shift_distinguished T mem n) (-1)
  have pos : Int.negOnePow n = 1 := evenSign p
  have zero : CategoryStruct.comp a (legB R) = 0 := by
    change CategoryStruct.comp a (HSMul.hSMul t (G.map (HSMul.hSMul (Int.negOnePow n)
      (F.map (DerivedCategory.Q.map (lowerProjection X p)))))) = 0
    rw [pos, one_smul, Linear.comp_units_smul]
    exact (congrArg (fun x => HSMul.hSMul t x) kill).trans (smul_zero _)
  refine Exists.elim (triMiddle R good a zero) fun b hb => ?_
  let c : Quiver.Hom (openSource X (Min.min U V)) (OddFiltered X p) := b
  refine Exists.intro (HSMul.hSMul t c) ?_
  change a = CategoryStruct.comp c (HSMul.hSMul t (G.map (HSMul.hSMul (Int.negOnePow n)
    (F.map (DerivedCategory.Q.map (hodgeFilteredDeRhamInclusion X p)))))) at hb
  rw [pos, one_smul, Linear.comp_units_smul] at hb
  rw [Linear.units_smul_comp]
  exact hb.symm

end
end LegendreTensor.Hodge
