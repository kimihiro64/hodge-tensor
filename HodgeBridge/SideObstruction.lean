/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PrimitiveBoundary

/-!
# A joint connecting class for all choices of analytic lifts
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

attribute [local instance] lowerChange_iso

local macro "coverExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "yoneda_exact\u2082")
local macro "fiberExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "coyoneda_exact\u2081")
local macro "lowerExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "coyoneda_exact\u2083")
local macro "triZeroAB" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated "comp_distTriang_mor_zero\u2081\u2082")
local macro "triZeroBC" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated "comp_distTriang_mor_zero\u2082\u2083")

variable (U V J : Opens (TopCat.of (ComplexPoint X)))

abbrev JoinedF := Quiver.Hom (openSource X (Max.max U J)) (EvenF X p)
abbrev JoinedLower := Quiver.Hom (openSource X (Max.max U J)) (OddLower X p)

/-- Subtract one connecting class on the union before restricting.
The same choice must work on both sides. -/
def clearsSides (t : JoinedF X p U J) : Prop :=
  Exists fun z : JoinedLower X p U J =>
    CategoryStruct.comp (legB (coverTriangle X U J)) t =
      CategoryStruct.comp (legB (coverTriangle X U J))
        (CategoryStruct.comp z (lowerConnecting X p))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
theorem clearsSides.change (a b : JoinedF X p U J)
    (same : CategoryStruct.comp a (upInclusion X p) =
      CategoryStruct.comp b (upInclusion X p)) (ok : clearsSides X p U J a) :
    clearsSides X p U J b := by
  have kill : CategoryStruct.comp (b-a)
      ((shiftFunctor _ (1 : Int)).map (legA (lowerTriangle X p))) = 0 := by
    erw [shifted_inclusion, CategoryTheory.Functor.map_neg, Preadditive.comp_neg]
    change -(CategoryStruct.comp (b-a) (upInclusion X p)) = 0
    rw [Preadditive.sub_comp, same, sub_self, neg_zero]
  refine Exists.elim (fiberExact _ (lower_distinguished X p) (b-a) kill) fun c hc =>
    Exists.elim ok fun d hd => ?_
  let y : JoinedLower X p U J := c
  refine Exists.intro (y+d) ?_
  have eq : b-a = CategoryStruct.comp y (lowerConnecting X p) := hc
  erw [Preadditive.add_comp, <- eq, Preadditive.comp_add, <- hd, Preadditive.comp_sub,
    sub_add_cancel]

abbrev SideLower := Quiver.Hom (vertexB (coverTriangle X U J)) (OddLower X p)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
private theorem side_exact (row : SideLower X p U J) (f : JoinedF X p U J)
    (hf : CategoryStruct.comp row (lowerConnecting X p) =
      CategoryStruct.comp (legB (coverTriangle X U J)) f) :
    (Exists fun s : SideForms X p U J =>
      CategoryStruct.comp (legA (coverTriangle X U J)) row =
      CategoryStruct.comp (legA (coverTriangle X U J))
        (CategoryStruct.comp s (legB (lowerTriangle X p)))) <->
      clearsSides X p U J f := by
  let T := coverTriangle X U J
  let L := lowerTriangle X p
  constructor
  next =>
    intro h
    refine Exists.elim h fun s hs => ?_
    let b : SideLower X p U J := CategoryStruct.comp s (legB L)
    have kill : CategoryStruct.comp (legA T) (row-b) = 0 :=
      (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr hs)
    refine Exists.elim (coverExact T (cover_distinguished X U J) (row-b) kill)
      fun z hz => Exists.intro z ?_
    have zero : CategoryStruct.comp b (lowerConnecting X p) = 0 := by
      unfold b lowerConnecting L
      erw [Category.assoc, triZeroBC _ (lower_distinguished X p), comp_zero]
    change row-b = CategoryStruct.comp (legB (coverTriangle X U J)) z at hz
    erw [<- Category.assoc (legB (coverTriangle X U J)) z, <- hz, Preadditive.sub_comp,
      zero, sub_zero, hf]
  next =>
    intro h
    refine Exists.elim h fun z hz => ?_
    let b : SideLower X p U J := CategoryStruct.comp (legB T) z
    have kill : CategoryStruct.comp (row-b) (lowerConnecting X p) = 0 := by
      rw [Preadditive.sub_comp, hf, hz]
      unfold b T
      erw [Category.assoc, sub_self]
    refine Exists.elim (lowerExact L (lower_distinguished X p) (row-b) kill)
      fun s hs => Exists.intro s ?_
    have zero : CategoryStruct.comp (legA T) b = 0 := by
      unfold b
      rw [<- Category.assoc, triZeroAB _ (cover_distinguished X U J), zero_comp]
    change CategoryStruct.comp (legA T) row =
      CategoryStruct.comp (legA T) (CategoryStruct.comp s (legB L))
    erw [<- hs, Preadditive.comp_sub, zero, sub_zero]

variable (e : ReducedInput X p) (a : LowerInput X p hp U) (q : OverlapInput X p hp U V)

def oneCorrection (t : Quiver.Hom (openSource X U) (OddForms X p)) :
    SideForms X p U J :=
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  CategoryStruct.comp (F.map (biprod.fst (X := openFree X U) (Y := openFree X J))) t

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
/-- If the original filtered obstruction vanishes, one de Rham
correction on U works before all charts, transitions and radii. -/
theorem fixed_correction (r : FromReduced X p hp) (hr : relatesBoundary X p hp r)
    (ha : isPrimitive X p hp U e a) (van : fromPrimitive X p hp U e r = 0) :
    Exists fun t : Quiver.Hom (openSource X U) (OddForms X p) =>
      CategoryStruct.comp t ((oddFunctor X p).map (lowerProjection X p)) =
        lowerReading X p hp U a /\
      forall V q, comparesPrimitives X p hp U V e a 0 q ->
        forall J (h : J <= V),
        complexMatch X p hp U J (restrictOdd X p hp U V q h) (oneCorrection X p U J t) := by
  have kill := reading_boundary X p hp U e r a hr ha
  rw [van, neg_zero] at kill
  refine Exists.elim (lowerExact _ (lower_distinguished X p) _ kill) fun b hb => ?_
  let t : Quiver.Hom (openSource X U) (OddForms X p) := -b
  have eq : CategoryStruct.comp t ((oddFunctor X p).map (lowerProjection X p)) =
      lowerReading X p hp U a := by
    erw [shifted_projection, Preadditive.comp_neg] at hb
    unfold t
    erw [Preadditive.neg_comp]
    exact hb.symm
  refine Exists.intro t (And.intro eq ?_)
  intro V q comp J h
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  let i := (siteFree X).map (homOfLE (inf_le_left : Min.min U J <= U))
  let j := (siteFree X).map (homOfLE (inf_le_right : Min.min U J <= J))
  have leg : CategoryStruct.comp (legA (coverTriangle X U J)) (oneCorrection X p U J t) =
      CategoryStruct.comp (openIn X (inf_le_left : Min.min U J <= U)) t := by
    change CategoryStruct.comp (F.map (biprod.lift i (-j)))
      (CategoryStruct.comp (F.map (biprod.fst (X := openFree X U) (Y := openFree X J))) t) =
        CategoryStruct.comp (F.map i) t
    rw [<- Category.assoc, <- CategoryTheory.Functor.map_comp, biprod.lift_fst]
  unfold complexMatch
  erw [shrunk_value X p hp U V e a q comp h, leg, Category.assoc, eq]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5600 in
set_option backward.isDefEq.respectTransparency false in
/-- This checks the original filtered witness. The lower class
on the union must clear its restrictions on both sides at once.
Existence of a match therefore cannot be changed by varying the
reduced representative or the choice of the first primitive. -/
theorem match_iff_clears (ha : isPrimitive X p hp U e a)
    (hb : isPrimitive X p hp V e 0) (comp : comparesPrimitives X p hp U V e a 0 q)
    (h : J <= V) (s : FilteredSource X p)
    (image : filteredToDeRhamCohomology X p (2*p : Nat) s =
      fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e)) :
    (Exists fun b => complexMatch X p hp U J (restrictOdd X p hp U V q h) b) <->
      clearsSides X p U J (onFiltered X p (Max.max U J) s) := by
  refine Exists.elim (boundary_comparison X p hp) fun r hr => ?_
  let f := fromPrimitive X p hp (Max.max U J) e r
  let t := onFiltered X p (Max.max U J) s
  have same : CategoryStruct.comp f (upInclusion X p) =
      CategoryStruct.comp t (upInclusion X p) := by
    unfold t f
    rw [fromPrimitive_map X p hp _ e r hr, onFiltered_map, image]
  have changeLift : clearsSides X p U J f <-> clearsSides X p U J t :=
    Iff.intro (clearsSides.change X p U J f t same) (clearsSides.change X p U J t f same.symm)
  let T := coverTriangle X U J
  let row : SideLower X p U J := CategoryStruct.comp (onBoth X p hp U J a 0)
    (inv (lowerChange X p hp))
  have zero : isPrimitive X p hp J e 0 := by
    unfold isPrimitive at hb
    unfold isPrimitive
    rw [zero_comp] at hb
    rw [zero_comp, <- analyticOn_natural X p hp h, <- hb, comp_zero]
  have hf : CategoryStruct.comp row (lowerConnecting X p) =
      CategoryStruct.comp (legB T) f := by
    unfold row T f fromPrimitive
    erw [Category.assoc, <- hr.1, <- Category.assoc, <- both_restrict X p hp U J e a 0 ha zero,
      Category.assoc]
  have low : CategoryStruct.comp (legA T) row =
      -(CategoryStruct.comp (restrictOdd X p hp U V q h) ((oddFunctor X p).map (compareLow X p))) := by
    unfold row T
    erw [<- Category.assoc, both_difference, comp_zero, sub_zero,
      shrunk_value X p hp U V e a q comp h]
    unfold lowerReading
    erw [Preadditive.comp_neg, neg_neg, Category.assoc]
  refine Iff.trans ?_ ((side_exact X p U J row f hf).trans changeLift)
  apply exists_congr
  intro b
  unfold complexMatch
  unfold T at low
  erw [low, shifted_projection, Preadditive.comp_neg, Preadditive.comp_neg, neg_inj, Category.assoc (legA (coverTriangle X U J)) b]

end
end LegendreTensor.Hodge
