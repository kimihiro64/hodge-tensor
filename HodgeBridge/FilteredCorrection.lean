/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredTransition

/-!
# Complex corrections and rational nonsplitting on a single intersection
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
local macro "vertexB" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2082")

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

abbrev OddRational := (oddFunctor X p).obj (constantFieldSheafComplexInt Rat X)

abbrev OddReturn := Quiver.Hom (OddForms X p) (OddRational X p)

abbrev SideForms := Quiver.Hom (vertexB (coverTriangle X U V)) (OddForms X p)
abbrev OnMeeting (Y : AnalyticDerived X) :=
  Quiver.Hom (openSource X (Min.min U V)) Y

def fromSides {Y : AnalyticDerived X} (v : OnMeeting X U V Y) : Prop :=
  Exists fun b : Quiver.Hom (vertexB (coverTriangle X U V)) Y =>
    CategoryStruct.comp (legA (coverTriangle X U V)) b = v

variable (u : OverlapInput X p hp U V) (b : SideForms X p U V)

/-- The test compares in the lower complex. The side corrections
may be complex, with no rationality requirement. -/
def complexMatch : Prop :=
  CategoryStruct.comp u ((oddFunctor X p).map (compareLow X p)) =
    CategoryStruct.comp (CategoryStruct.comp (legA (coverTriangle X U V)) b)
      ((oddFunctor X p).map (lowerProjection X p))

def filteredImage (w : OnMeeting X U V (OddFiltered X p)) : OnMeeting X U V (OddForms X p) :=
  CategoryStruct.comp w ((oddFunctor X p).map (hodgeFilteredDeRhamInclusion X p))

def correctedImage : OnMeeting X U V (OddForms X p) :=
  @Sub.sub (OnMeeting X U V (OddForms X p)) _
    (CategoryStruct.comp u (oddComparison X p))
    (CategoryStruct.comp (legA (coverTriangle X U V)) b)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5100 in
set_option backward.isDefEq.respectTransparency false in
theorem lift_complex_match (m : complexMatch X p hp U V u b) :
    Exists fun w => filteredImage X p U V w = correctedImage X p hp U V u b := by
  apply lift_odd_forms X p U V
  unfold complexMatch compareLow at m
  unfold correctedImage oddComparison
  erw [Preadditive.sub_comp, Category.assoc, <- CategoryTheory.Functor.map_comp,
    m, sub_self]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5300 in
set_option backward.isDefEq.respectTransparency false in
/-- Return the specific filtered lift through any one retraction.
The discrepancy from u is the restriction of a known side class. -/
theorem recover_filtered (w : OnMeeting X U V (OddFiltered X p))
    (lift : filteredImage X p U V w = correctedImage X p hp U V u b)
    (r : OddReturn X p) (ret : CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _) :
    @HAdd.hAdd (OverlapInput X p hp U V) (OverlapInput X p hp U V)
      (OverlapInput X p hp U V) _
      (CategoryStruct.comp (filteredImage X p U V w) r)
      (CategoryStruct.comp (legA (coverTriangle X U V)) (CategoryStruct.comp b r)) = u := by
  rw [lift]
  unfold correctedImage
  erw [Preadditive.sub_comp, Category.assoc, ret, Category.comp_id, Category.assoc, sub_add_cancel]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5300 in
set_option backward.isDefEq.respectTransparency false in
theorem recover_sides (w : OnMeeting X U V (OddFiltered X p))
    (lift : filteredImage X p U V w = correctedImage X p hp U V u b)
    (r : OddReturn X p) (ret : CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _)
    (sides : fromSides X U V (CategoryStruct.comp (filteredImage X p U V w) r)) :
    fromSides X U V u := by
  refine Exists.elim sides fun d hd =>
    Exists.intro (d + CategoryStruct.comp b r) ?_
  erw [Preadditive.comp_add, hd]
  exact recover_filtered X p hp U V u b w lift r ret

/-- A filtered representative which fails every rational return
test, even choosing the retraction after the representative. -/
def persistentFiltered (w : OnMeeting X U V (OddFiltered X p)) : Prop :=
  Not (fromSides X U V (filteredImage X p U V w)) /\
  forall r : OddReturn X p, CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _ ->
    Not (fromSides X U V (CategoryStruct.comp (filteredImage X p U V w) r))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5400 in
theorem persistent_of_match (no : Not (fromSides X U V u))
    (m : complexMatch X p hp U V u b) :
    (Exists fun w => filteredImage X p U V w = correctedImage X p hp U V u b) /\
    forall w, filteredImage X p U V w = correctedImage X p hp U V u b ->
      persistentFiltered X p U V w := by
  refine And.intro (lift_complex_match X p hp U V u b m) ?_
  intro w hw
  have reject (r : OddReturn X p)
      (ret : CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _) :
      Not (fromSides X U V (CategoryStruct.comp (filteredImage X p U V w) r)) :=
    fun h => no (recover_sides X p hp U V u b w hw r ret h)
  refine And.intro ?_ reject
  intro lift
  refine Exists.elim (odd_retraction X p) fun r hr =>
    Exists.elim lift fun d hd => reject r hr (Exists.intro (CategoryStruct.comp d r) ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun z => CategoryStruct.comp z r) hd)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5200 in
/-- In particular, the exact rational remainder constructed from
the original two local primitives has a nonsplit filtered lift. -/
theorem filtered_of_remainder (rem : oddRemainder X p hp U V u) :
    Exists fun w => filteredImage X p U V w = CategoryStruct.comp u (oddComparison X p) /\
      persistentFiltered X p U V w := by
  have good : complexMatch X p hp U V u 0 := by
    unfold complexMatch
    rw [comp_zero, zero_comp]
    exact odd_killed X p hp U V u rem.1
  have h := persistent_of_match X p hp U V u 0 rem.2 good
  refine Exists.elim h.1 fun w hw => Exists.intro w (And.intro ?_ (h.2 w hw))
  rw [hw]
  unfold correctedImage
  erw [comp_zero]
  exact sub_zero (show OnMeeting X U V (OddForms X p) from CategoryStruct.comp u (oddComparison X p))

end
end LegendreTensor.Hodge
