/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import GeometricReading

/-!
# The integrated analytic boundary vanishes on both sides of the cover
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

local macro "coverSecond" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2082")
local macro "coverThird" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2083")
local macro "coverZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated
    "comp_distTriang_mor_zero\u2082\u2083")

variable (X : CycleBase) (p : Nat) (B C : PatchOpen X)
    (q : OnMeeting X B C (OddRational X p))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact cover triangle works before and after deleting a closed
set. Neither open is required to be contractible. -/
theorem derived_boundary_zero :
    CategoryStruct.comp (openIn X (le_sup_left : B <= Max.max B C))
      (derivedOverlapBoundary X p B C q) = 0 /\
    CategoryStruct.comp (openIn X (le_sup_right : C <= Max.max B C))
      (derivedOverlapBoundary X p B C q) = 0 := by
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  let l := biprod.inl (X := openFree X B) (Y := openFree X C)
  let r := biprod.inr (X := openFree X B) (Y := openFree X C)
  let i := (siteFree X).map (homOfLE (le_sup_left : B <= Max.max B C))
  let j := (siteFree X).map (homOfLE (le_sup_right : C <= Max.max B C))
  let m := coverSecond (coverTriangle X B C)
  have left : CategoryStruct.comp (F.map l) m = openIn X (le_sup_left : B <= Max.max B C) := by
    change CategoryStruct.comp (F.map l) (F.map (biprod.desc i j)) = F.map i
    unfold l
    rw [<- CategoryTheory.Functor.map_comp, biprod.inl_desc]
  have right : CategoryStruct.comp (F.map r) m = openIn X (le_sup_right : C <= Max.max B C) := by
    change CategoryStruct.comp (F.map r) (F.map (biprod.desc i j)) = F.map j
    unfold r
    rw [<- CategoryTheory.Functor.map_comp, biprod.inr_desc]
  have die : CategoryStruct.comp m (derivedOverlapBoundary X p B C q) = 0 := by
    unfold derivedOverlapBoundary
    have e : CategoryStruct.comp m (coverThird (coverTriangle X B C)) = 0 :=
      coverZero _ (cover_distinguished X B C)
    let a := coverThird (coverTriangle X B C)
    let t := (shiftFunctor (AnalyticDerived X) (1 : Int)).map q
    erw [<- Category.assoc m (CategoryStruct.comp a t), <- Category.assoc m a t, e,
      zero_comp, zero_comp]
  constructor
  next => erw [<- left, Category.assoc, die, comp_zero]
  next => erw [<- right, Category.assoc, die, comp_zero]

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

def boundaryPeriod :=
  integrateArrow X p (Max.max B C) (derivedOverlapBoundary X p B C q)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem boundaryPeriod_sides :
    (forall d : OpenGroup (2*p) B,
      boundaryPeriod X p B C q (openHomologyMap (2*p) le_sup_left d) = 0) /\
    (forall d : OpenGroup (2*p) C,
      boundaryPeriod X p B C q (openHomologyMap (2*p) le_sup_right d) = 0) := by
  let f := derivedOverlapBoundary X p B C q
  have side (W : PatchOpen X) (i : W <= Max.max B C)
      (zero : CategoryStruct.comp (openIn X i) f = 0) (d : OpenGroup (2*p) W) :
      boundaryPeriod X p B C q (openHomologyMap (2*p) i d) = 0 := by
    refine (integrateArrow_pull X p _ i f d).symm.trans ?_
    rw [zero, map_zero, LinearMap.zero_apply]
  have eq := derived_boundary_zero X p B C q
  exact And.intro (side B le_sup_left eq.1) (side C le_sup_right eq.2)

end
end LegendreTensor.Hodge
