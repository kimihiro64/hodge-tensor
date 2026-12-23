/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import RelativeCorrection

/-!
# One filtered class before every restriction and rational retraction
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

variable (U V W : Opens (TopCat.of (ComplexPoint X))) (y : ComplexPoint X)
    {J : Opens (TopCat.of (ComplexPoint X))}

def pullFiltered (w : OnMeeting X U W (OddFiltered X p)) (h : J <= W) :
    OnMeeting X U J (OddFiltered X p) :=
  CategoryStruct.comp (openIn X (inf_le_inf (le_refl U) h)) w

/-- One class works at every scale. The test does not mention
the original Hodge class, its analytic lift, or the stratum. -/
def filteredGerm : Prop :=
  Exists fun N : Opens (TopCat.of (ComplexPoint X)) => Membership.mem N y /\
    Exists fun w : OnMeeting X U N (OddFiltered X p) =>
      forall J : Opens (TopCat.of (ComplexPoint X)), Membership.mem J y ->
        forall h : J <= N, persistentFiltered X p U J (pullFiltered X p U N w h)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4900 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] in
private theorem right_side {Y : AnalyticDerived X} (t : Quiver.Hom (openSource X W) Y) :
    fromSides X U W
      (CategoryStruct.comp (openIn X (inf_le_right : Min.min U W <= W)) t) := by
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  let i := (siteFree X).map (homOfLE (inf_le_left : Min.min U W <= U))
  let j := (siteFree X).map (homOfLE (inf_le_right : Min.min U W <= W))
  let k := F.map (biprod.snd (X := openFree X U) (Y := openFree X W))
  refine Exists.intro (-(CategoryStruct.comp k t)) ?_
  change CategoryStruct.comp (F.map (biprod.lift i (-j))) (-(CategoryStruct.comp k t)) =
    CategoryStruct.comp (F.map j) t
  unfold k
  rw [Preadditive.comp_neg, <- Category.assoc, <- CategoryTheory.Functor.map_comp,
    biprod.lift_snd, CategoryTheory.Functor.map_neg, Preadditive.neg_comp, neg_neg]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
theorem filteredGerm.outside (germ : filteredGerm X p U y) :
    Not (Membership.mem U y) := by
  intro hy
  refine Exists.elim germ fun N hn => Exists.elim hn.2 fun w hw =>
    (hw (Min.min U N) (And.intro hy hn.1) inf_le_right).1 ?_
  unfold filteredImage pullFiltered
  rw [Category.assoc]
  exact right_side X U (Min.min U N) (filteredImage X p U N w)

variable (q : OverlapInput X p hp U V) (t : OldCorrection X p U)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
/-- The correction is on U. Its signed image therefore restricts
without any new choice on the smaller chart. -/
theorem pull_corrected (h : W <= V) (j : J <= W)
    (w : OnMeeting X U W (OddFiltered X p))
    (lift : filteredImage X p U W w =
      correctedImage X p hp U W (restrictOdd X p hp U V q h) (oneCorrection X p U W t)) :
    filteredImage X p U J (pullFiltered X p U W w j) =
      correctedImage X p hp U J (restrictOdd X p hp U V q (j.trans h))
        (oneCorrection X p U J t) := by
  let i := inf_le_inf (le_refl U) j
  have val : filteredImage X p U J (pullFiltered X p U W w j) =
      CategoryStruct.comp (openIn X i) (filteredImage X p U W w) :=
    Category.assoc _ _ _
  rw [val, lift]
  unfold correctedImage restrictOdd
  erw [oneCorrection_value, oneCorrection_value, Preadditive.comp_sub,
    <- Category.assoc (openIn X i), <- Category.assoc (openIn X i),
    openIn_trans, <- Category.assoc (openIn X i), openIn_trans]
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5500 in
theorem filteredGerm_of_match (h : W <= V) (hy : Membership.mem W y)
    (matching : forall J (k : J <= V), J <= W ->
      complexMatch X p hp U J (restrictOdd X p hp U V q k) (oneCorrection X p U J t))
    (no : forall J : Opens (TopCat.of (ComplexPoint X)), Membership.mem J y ->
      J <= W -> forall k : J <= V, Not (fromSides X U J (restrictOdd X p hp U V q k))) :
    filteredGerm X p U y := by
  refine Exists.elim (lift_complex_match X p hp U W _ _ (matching W h le_rfl))
    fun w hw => Exists.intro W (And.intro hy (Exists.intro w ?_))
  intro J hJ j
  have k := j.trans h
  exact (persistent_of_match X p hp U J _ _ (no J hJ j k) (matching J k j)).2 _
    (pull_corrected X p hp U V W q t h j w hw)

end
end LegendreTensor.Hodge
