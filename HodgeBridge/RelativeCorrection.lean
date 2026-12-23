/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import RelativeLower

/-!
# An extension on the original open from a relative lower lift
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

local macro "lowerExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "coyoneda_exact\u2083")

variable (U W : Opens (TopCat.of (ComplexPoint X))) (y : ComplexPoint X)
    (e : ReducedInput X p) (r : FromReduced X p hp)

private abbrev leftSide :=
  (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
    (biprod.inl (X := openFree X U) (Y := openFree X W))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4700 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] in
private theorem leftSide_value :
    CategoryStruct.comp (leftSide X U W) (legB (coverTriangle X U W)) =
      openIn X (le_sup_left : U <= Max.max U W) := by
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  let i := (siteFree X).map (homOfLE (le_sup_left : U <= Max.max U W))
  let j := (siteFree X).map (homOfLE (le_sup_right : W <= Max.max U W))
  change CategoryStruct.comp (F.map (biprod.inl (X := openFree X U) (Y := openFree X W)))
    (F.map (biprod.desc i j)) = F.map i
  rw [<- CategoryTheory.Functor.map_comp, biprod.inl_desc]

omit [IsIntegral X.left] [Smooth X.hom] in
private theorem restrict_joint {B C D E : AnalyticDerived X}
    (u : Quiver.Hom B C) (v : Quiver.Hom C D) (w : Quiver.Hom B D)
    (val : CategoryStruct.comp u v = w) {a b : Quiver.Hom D E}
    (h : CategoryStruct.comp v a = CategoryStruct.comp v b) :
    CategoryStruct.comp w a = CategoryStruct.comp w b := by
  rw [<- val, Category.assoc, Category.assoc, h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5300 in
set_option backward.isDefEq.respectTransparency false in
include hp in
/-- Shrink at a point of the second patch so that the joint
correction becomes a relative class on the original open. -/
theorem relative_of_clear (hy : Membership.mem W y)
    (clear : clearsSides X p U W (fromPrimitive X p hp (Max.max U W) e r)) :
    relativeNear X p U y (fromPrimitive X p hp U e r) := by
  let i : U <= Max.max U W := le_sup_left
  refine Exists.elim clear fun z hz =>
    Exists.elim (lower_zero_near X p hp (Max.max U W) y z (Or.inr hy))
      fun N hn => Exists.elim hn.2 fun h die =>
      Exists.intro N (And.intro hn.1 ((relative_lower_iff X p U N _).mpr
        (Exists.intro (CategoryStruct.comp (openIn X i) z) (And.intro ?_ ?_))))
  next =>
    rw [Category.assoc, <- fromPrimitive_natural X p hp _ e r U i]
    exact (restrict_joint X _ _ _ (leftSide_value X U W) hz).symm
  next =>
    let j : Min.min U N <= N := inf_le_right
    let k : Min.min U N <= U := inf_le_left
    have eq : CategoryStruct.comp (openIn X k) (openIn X i) =
        CategoryStruct.comp (openIn X j) (openIn X h) :=
      (openIn_trans X k i).trans (openIn_trans X j h).symm
    erw [<- Category.assoc, eq, Category.assoc, die, comp_zero]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5400 in
theorem relative_of_filtered_clear (hr : relatesBoundary X p hp r)
    (s : FilteredSource X p) (hy : Membership.mem W y)
    (image : filteredToDeRhamCohomology X p (2*p : Nat) s =
      fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e))
    (clear : clearsSides X p U W (onFiltered X p (Max.max U W) s)) :
    relativeNear X p U y (fromPrimitive X p hp U e r) := by
  refine relative_of_clear X p hp U W y e r hy (clearsSides.change X p U W _ _ ?_ clear)
  rw [onFiltered_map, fromPrimitive_map X p hp _ e r hr, image]

abbrev OldCorrection := Quiver.Hom (openSource X U) (OddForms X p)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
theorem oneCorrection_value (t : OldCorrection X p U) :
    CategoryStruct.comp (legA (coverTriangle X U W)) (oneCorrection X p U W t) =
      CategoryStruct.comp (openIn X (inf_le_left : Min.min U W <= U)) t := by
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  let i := (siteFree X).map (homOfLE (inf_le_left : Min.min U W <= U))
  let j := (siteFree X).map (homOfLE (inf_le_right : Min.min U W <= W))
  change CategoryStruct.comp (F.map (biprod.lift i (-j)))
    (CategoryStruct.comp (F.map (biprod.fst (X := openFree X U) (Y := openFree X W))) t) =
      CategoryStruct.comp (F.map i) t
  rw [<- Category.assoc, <- CategoryTheory.Functor.map_comp, biprod.lift_fst]

variable (a : LowerInput X p hp U)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5600 in
set_option backward.isDefEq.respectTransparency false in
/-- The same correction on U realizes every smaller match.
No vanishing of the filtered class on U is required. -/
theorem correction_of_relative (hr : relatesBoundary X p hp r)
    (ha : isPrimitive X p hp U e a)
    (rel : relativeLower X p U W (fromPrimitive X p hp U e r)) :
    Exists fun t : OldCorrection X p U =>
      forall V q, comparesPrimitives X p hp U V e a 0 q ->
        forall J (h : J <= V), J <= W ->
        complexMatch X p hp U J (restrictOdd X p hp U V q h) (oneCorrection X p U J t) := by
  refine Exists.elim ((relative_lower_iff X p U W _).mp rel) fun z hz => ?_
  let c := lowerReading X p hp U a + z
  have kill : CategoryStruct.comp c (lowerConnecting X p) = 0 := by
    unfold c
    rw [Preadditive.add_comp, reading_boundary X p hp U e r a hr ha, hz.1, neg_add_cancel]
  refine Exists.elim (lowerExact _ (lower_distinguished X p) _ kill) fun b hb => ?_
  let t : OldCorrection X p U := -b
  have eq : CategoryStruct.comp t ((oddFunctor X p).map (lowerProjection X p)) = c := by
    erw [shifted_projection, Preadditive.comp_neg] at hb
    unfold t
    erw [Preadditive.neg_comp]
    exact hb.symm
  refine Exists.intro t ?_
  intro V q comp J h sub
  let j : Min.min U J <= Min.min U W := inf_le_inf le_rfl sub
  let k : Min.min U W <= U := inf_le_left
  have die : CategoryStruct.comp (openIn X (inf_le_left : Min.min U J <= U)) z = 0 := by
    rw [show openIn X (inf_le_left : Min.min U J <= U) =
      CategoryStruct.comp (openIn X j) (openIn X k) from (openIn_trans X j k).symm,
      Category.assoc, hz.2, comp_zero]
  unfold complexMatch
  erw [shrunk_value X p hp U V e a q comp h, oneCorrection_value,
    Category.assoc (openIn X (inf_le_left : Min.min U J <= U)) t, eq]
  unfold c
  rw [Preadditive.comp_add, die, add_zero]

end
end LegendreTensor.Hodge
