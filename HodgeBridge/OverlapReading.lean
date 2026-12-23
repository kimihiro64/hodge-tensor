/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CutReading

/-!
# The exact ambient period of a rational overlap arrow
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
local macro "zeroCycle" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated "comp_distTriang_mor_zero\u2083\u2081")

variable (U V : PatchOpen X)
    {B C : PatchOpen X} (q : OnMeeting X U V (OddRational X p))

/-- Undo the shift in the connecting arrow before comparing
its value to a degree 2p ambient restriction. -/
def derivedOverlapBoundary : EvenReading X p (Max.max U V) :=
  CategoryStruct.comp
    (CategoryStruct.comp (legC (coverTriangle X U V)) ((shiftFunctor _ (1 : Int)).map q))
    ((shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.hom.app
      (analyticTarget X (constantFieldSheafComplexInt Rat X) (2*p : Nat)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem derivedOverlapBoundary_add (w : OnMeeting X U V (OddRational X p)) :
    derivedOverlapBoundary X p U V (q+w) =
      derivedOverlapBoundary X p U V q + derivedOverlapBoundary X p U V w := by
  unfold derivedOverlapBoundary
  erw [CategoryTheory.Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem derivedOverlapBoundary_sides (h : fromSides X U V q) :
    derivedOverlapBoundary X p U V q = 0 := by
  refine Exists.elim h fun r hr => ?_
  unfold derivedOverlapBoundary
  rw [<- hr, CategoryTheory.Functor.map_comp, <- Category.assoc,
    zeroCycle _ (cover_distinguished X U V), zero_comp, zero_comp]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem derivedOverlapBoundary_first (h : B <= U) :
    derivedOverlapBoundary X p B V
        (CategoryStruct.comp (openIn X (inf_le_inf h (le_refl V))) q) =
      CategoryStruct.comp (openIn X (sup_le_sup h (le_refl V))) (derivedOverlapBoundary X p U V q) := by
  unfold derivedOverlapBoundary
  rw [CategoryTheory.Functor.map_comp, <- Category.assoc,
    first_boundary_natural X U V h]
  simp only [Category.assoc]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem derivedOverlapBoundary_second (j : C <= V) :
    derivedOverlapBoundary X p U C
        (CategoryStruct.comp (openIn X (inf_le_inf (le_refl U) j)) q) =
      CategoryStruct.comp (openIn X (sup_le_sup (le_refl U) j)) (derivedOverlapBoundary X p U V q) := by
  unfold derivedOverlapBoundary
  rw [CategoryTheory.Functor.map_comp, <- Category.assoc,
    cover_boundary_natural X U V j]
  simp only [Category.assoc]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem derivedOverlapBoundary_natural (h : B <= U) (j : C <= V) :
    derivedOverlapBoundary X p B C (CategoryStruct.comp (openIn X (inf_le_inf h j)) q) =
      CategoryStruct.comp (openIn X (sup_le_sup h j)) (derivedOverlapBoundary X p U V q) := by
  let u := inf_le_inf (le_refl B) j
  let v := inf_le_inf h (le_refl V)
  rw [show openIn X (inf_le_inf h j) = CategoryStruct.comp (openIn X u) (openIn X v) from
    (openIn_trans X u v).symm, Category.assoc, derivedOverlapBoundary_second X p B V _ j,
    derivedOverlapBoundary_first X p U V q h, <- Category.assoc, openIn_trans]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5600 in
set_option backward.isDefEq.respectTransparency false in
/-- The sign is fixed by the inverse rotation in the primitive triangle. -/
theorem transition_boundary (e : ReducedInput X p)
    (a : LowerInput X p hp U) (c : LowerInput X p hp V)
    (comp : comparesPrimitives X p hp U V e a c q) :
    derivedOverlapBoundary X p U V q = rationalArrow X p (Max.max U V) (reducedBetti X p hp e) := by
  let T := primitiveTriangle X p hp
  let j := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso
  have leg : legC (primitiveTriangle X p hp).invRotate =
      CategoryStruct.comp (legB (primitiveTriangle X p hp)) (j.inv.app (vertexC T)) := rfl
  have cancel : CategoryStruct.comp (j.inv.app (vertexC T)) (j.hom.app (vertexC T)) =
      CategoryStruct.id _ := (j.app (vertexC T)).inv_hom_id
  have drop : CategoryStruct.comp (legC (primitiveTriangle X p hp).invRotate)
      (j.hom.app (vertexC T)) = legB (primitiveTriangle X p hp) := by
    erw [leg, Category.assoc (legB (primitiveTriangle X p hp)) (j.inv.app (vertexC T))
      (j.hom.app (vertexC T)), cancel, Category.comp_id]
  unfold derivedOverlapBoundary rationalArrow reducedBetti
  erw [comp.2, AddEquiv.symm_apply_apply]
  let f := analyticOn X p hp (Max.max U V) e
  exact (Category.assoc f (legC (primitiveTriangle X p hp).invRotate)
    (j.hom.app (vertexC T))).trans ((congrArg (fun m => CategoryStruct.comp f m) drop).trans
      (analytic_boundary X p hp (Max.max U V) e))

end
end LegendreTensor.Hodge
