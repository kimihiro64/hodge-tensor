/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredAnnulus
import PrimitiveGerm

/-!
# The signed lower reading when the chart primitive vanishes
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (p : Nat) (hp : 0 < p)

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

abbrev OddLower := (oddFunctor X p).obj (lowerForms X p)

/-- Reconcile shifting the primitive backwards before the even
shift with shifting the rational comparison backwards afterwards. -/
def lowerChange : Quiver.Hom (OddLower X p) (vertexA (primitiveTriangle X p hp)) :=
  let n : Int := ((2*p : Nat) : Int)
  let T := DerivedCategory.triangleOfSES (reduced_exact X p hp)
  let P := primitiveTriangle X p hp
  let F := shiftFunctor (AnalyticDerived X) n
  let G := shiftFunctor (AnalyticDerived X) (-1 : Int)
  let i := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv.app (vertexC T.invRotate)
  let j := (shiftFunctorComm (AnalyticDerived X) (1 : Int) n).hom.app
    (vertexA T.invRotate.invRotate)
  let k := (shiftEquiv (AnalyticDerived X) (1 : Int)).unitIso.inv.app (vertexA P)
  CategoryStruct.comp (G.map (F.map i)) (CategoryStruct.comp (G.map j) k)

set_option maxRecDepth 4600 in
theorem lowerChange_iso : IsIso (lowerChange X p hp) := by
  let n : Int := ((2*p : Nat) : Int)
  let T := DerivedCategory.triangleOfSES (reduced_exact X p hp)
  let P := primitiveTriangle X p hp
  let F := shiftFunctor (AnalyticDerived X) n
  let G := shiftFunctor (AnalyticDerived X) (-1 : Int)
  let i := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.symm.app (vertexC T.invRotate)
  let j := (shiftFunctorComm (AnalyticDerived X) (1 : Int) n).app
    (vertexA T.invRotate.invRotate)
  let k := (shiftEquiv (AnalyticDerived X) (1 : Int)).unitIso.symm.app (vertexA P)
  exact ((G.mapIso (F.mapIso i)).trans ((G.mapIso j).trans k)).isIso_hom

attribute [local instance] lowerChange_iso

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5400 in
set_option backward.isDefEq.respectTransparency false in
theorem signed_change :
    legA (primitiveTriangle X p hp).invRotate =
      -(CategoryStruct.comp ((oddFunctor X p).map (compareLow X p)) (lowerChange X p hp)) := by
  have sign : Int.negOnePow ((2*p : Nat) : Int) = 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Int.negOnePow_two_mul]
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
    rw [show Int.negOnePow n = 1 from sign, one_smul]
  change -(CategoryStruct.comp (G.map (legC P)) k) =
    -(CategoryStruct.comp (G.map (F.map f)) (lowerChange X p hp))
  rw [step, F.map_comp, G.map_comp, G.map_comp, Category.assoc, Category.assoc]
  rfl

variable (U V : Opens (TopCat.of (ComplexPoint X))) (e : ReducedInput X p)
    (a : LowerInput X p hp U) (q : OverlapInput X p hp U V)

/-- One class on the original open before choosing any chart. -/
def lowerReading : Quiver.Hom (openSource X U) (OddLower X p) :=
  -(CategoryStruct.comp a (inv (lowerChange X p hp)))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
theorem zero_side_value (comp : comparesPrimitives X p hp U V e a 0 q) :
    CategoryStruct.comp q ((oddFunctor X p).map (compareLow X p)) =
      CategoryStruct.comp (openIn X (inf_le_left : Min.min U V <= U))
        (lowerReading X p hp U a) := by
  have h := comp.1
  erw [comp_zero, sub_zero, signed_change, Preadditive.comp_neg, <- Category.assoc] at h
  apply (cancel_mono (lowerChange X p hp)).mp
  unfold lowerReading
  erw [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc
    (openIn X (inf_le_left : Min.min U V <= U)), Category.assoc a, IsIso.inv_hom_id, Category.comp_id]
  exact neg_eq_iff_eq_neg.mp h.symm

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
/-- The same reading gives the lower comparison on all smaller opens. -/
theorem shrunk_value (comp : comparesPrimitives X p hp U V e a 0 q)
    {J : Opens (TopCat.of (ComplexPoint X))} (h : J <= V) :
    CategoryStruct.comp (restrictOdd X p hp U V q h) ((oddFunctor X p).map (compareLow X p)) =
      CategoryStruct.comp (openIn X (inf_le_left : Min.min U J <= U))
        (lowerReading X p hp U a) := by
  have eq : CategoryStruct.comp (openIn X (inf_le_inf (le_refl U) h))
      (openIn X (inf_le_left : Min.min U V <= U)) =
        openIn X (inf_le_left : Min.min U J <= U) := by
    unfold openIn
    rw [<- CategoryTheory.Functor.map_comp, <- CategoryTheory.Functor.map_comp]
    rfl
  unfold restrictOdd
  erw [Category.assoc, zero_side_value X p hp U V e a q comp, <- Category.assoc, eq]

end
end LegendreTensor.Hodge
