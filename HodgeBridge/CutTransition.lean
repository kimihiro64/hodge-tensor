/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TwoSidedCharge

/-!
# Restrict the original transition on both opens
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory siteDerived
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
local macro "lastSquare" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.TriangleMorphism "comm\u2083")

variable (U V : Opens (TopCat.of (ComplexPoint X))) {J : Opens (TopCat.of (ComplexPoint X))}

private abbrev leftOpenMap {W Z : Opens (TopCat.of (ComplexPoint X))} (h : W <= Z) :=
  (siteFree X).map (homOfLE h)

private abbrev leftCoverRow := (_root_.Opens.mayerVietorisSquare U V).shortComplex

private def leftCoverMap (h : J <= U) :
    Quiver.Hom (leftCoverRow X J V) (leftCoverRow X U V) := by
  let a := leftOpenMap X (inf_le_inf h (le_refl V))
  let b := leftOpenMap X h
  let c := leftOpenMap X (le_refl V)
  let d := leftOpenMap X (sup_le_sup h (le_refl V))
  refine ShortComplex.homMk a (biprod.map b c) d ?_ ?_
  next =>
    change CategoryStruct.comp a (biprod.lift
      (leftOpenMap X (inf_le_left : Min.min U V <= U))
      (-(leftOpenMap X (inf_le_right : Min.min U V <= V)))) =
      CategoryStruct.comp (biprod.lift (leftOpenMap X (inf_le_left : Min.min J V <= J))
        (-(leftOpenMap X (inf_le_right : Min.min J V <= V)))) (biprod.map b c)
    apply biprod.hom_ext
    next =>
      simp only [Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc, a, b, leftOpenMap, <- CategoryTheory.Functor.map_comp]
      all_goals rfl
    next =>
      simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, a, c, leftOpenMap,
        <- CategoryTheory.Functor.map_comp]
      all_goals rfl
  next =>
    change CategoryStruct.comp (biprod.map b c) (biprod.desc
      (leftOpenMap X (le_sup_left : U <= Max.max U V))
      (leftOpenMap X (le_sup_right : V <= Max.max U V))) =
      CategoryStruct.comp (biprod.desc (leftOpenMap X (le_sup_left : J <= Max.max J V))
        (leftOpenMap X (le_sup_right : V <= Max.max J V))) d
    apply biprod.hom_ext'
    next =>
      simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_desc, b, d, leftOpenMap,
        <- CategoryTheory.Functor.map_comp]
      all_goals rfl
    next =>
      simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.inr_desc, c, d, leftOpenMap,
        <- CategoryTheory.Functor.map_comp]
      all_goals rfl

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem first_boundary_natural (h : J <= U) :
    CategoryStruct.comp (legC (coverTriangle X J V))
      ((shiftFunctor _ (1 : Int)).map (openIn X (inf_le_inf h (le_refl V)))) =
    CategoryStruct.comp (openIn X (sup_le_sup h (le_refl V)))
      (legC (coverTriangle X U V)) := by
  let m := ShortComplex.ShortExact.singleTriangle.map
    (_root_.Opens.mayerVietorisSquare J V).shortComplex_shortExact
    (_root_.Opens.mayerVietorisSquare U V).shortComplex_shortExact (leftCoverMap X U V h)
  exact lastSquare m

variable (e : ReducedInput X p) (a : LowerInput X p hp U)
    (q : OverlapInput X p hp U V)

def restrictFirst (h : J <= U) : OverlapInput X p hp J V :=
  CategoryStruct.comp (openIn X (inf_le_inf h (le_refl V))) q

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem first_primitive (h : J <= U) (ha : isPrimitive X p hp U e a) :
    isPrimitive X p hp J e (CategoryStruct.comp (openIn X h) a) := by
  unfold isPrimitive at ha
  unfold isPrimitive
  rw [Category.assoc, ha, analyticOn_natural]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5200 in
set_option backward.isDefEq.respectTransparency false in
/-- Pull the actual comparison through a deletion from the old
open. In particular the sign of the difference is unchanged. -/
theorem compare_first (h : J <= U)
    (comp : comparesPrimitives X p hp U V e a 0 q) :
    comparesPrimitives X p hp J V e (CategoryStruct.comp (openIn X h) a) 0
      (restrictFirst X p hp U V q h) := by
  unfold restrictFirst
  constructor
  next =>
    rw [Category.assoc, <- comp.1, comp_zero, sub_zero, comp_zero, sub_zero,
      <- Category.assoc, <- Category.assoc, openIn_trans, openIn_trans]
  next =>
    rw [CategoryTheory.Functor.map_comp, <- Category.assoc, first_boundary_natural X U V h,
      Category.assoc, comp.2, <- Category.assoc, analyticOn_natural]

variable [IsProjective X.hom] (A : Closeds X.left) (D : Closeds X.left)

/-- Restrict q first on the old open, then on the new chart.
Both restrictions use the very same cut. -/
def cutOdd : OverlapInput X p hp (cutOpen X A U D) (cutOpen X A V D) :=
  restrictOdd X p hp (cutOpen X A U D) V
    (restrictFirst X p hp U V q inf_le_left) inf_le_left

set_option maxHeartbeats 1850000 in
set_option maxRecDepth 5200 in
theorem cut_test (ha : isPrimitive X p hp U e a) (hv : isPrimitive X p hp V e 0)
    (comp : comparesPrimitives X p hp U V e a 0 q)
    (s : FilteredSource X p)
    (image : filteredToDeRhamCohomology X p (2*p : Nat) s =
      fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e)) :
    let B := cutOpen X A U D
    let C := cutOpen X A V D
    (Exists fun l => complexMatch X p hp B C (cutOdd X p hp U V q A D) l) <->
      clearsSides X p B C (onFiltered X p (Max.max B C) s) := by
  let j : cutOpen X A U D <= U := inf_le_left
  exact match_iff_clears X p hp _ V _ e _ _ (first_primitive X p hp U e a j ha) hv
    (compare_first X p hp U V e a q j comp) inf_le_left s image

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5300 in
theorem cut_nonsplit (comp : comparesPrimitives X p hp U V e a 0 q)
    (b : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p hp e) b = 1)
    (lift : carriesUnit X p (cutOpen X A U D) b (cutOpen X A V D)) :
    Not (fromSides X (cutOpen X A U D) (cutOpen X A V D) (cutOdd X p hp U V q A D)) := by
  let j : cutOpen X A U D <= U := inf_le_left
  have no := charged_nonsplit X p hp _ V e _ _
    _ (compare_first X p hp U V e a q j comp) inf_le_left b one lift
  intro split
  exact Exists.elim split fun l hl => no (Exists.intro l hl.symm)

variable {K : PatchOpen X}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5100 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem both_side_map (h : J <= U) (j : K <= V) :
    Exists fun m : Quiver.Hom (vertexB (coverTriangle X J K)) (vertexB (coverTriangle X U V)) =>
      CategoryStruct.comp (openIn X (inf_le_inf h j)) (legA (coverTriangle X U V)) =
        CategoryStruct.comp (legA (coverTriangle X J K)) m := by
  let a := leftOpenMap X (inf_le_inf h j)
  let b := leftOpenMap X h
  let c := leftOpenMap X j
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  refine Exists.intro (F.map (biprod.map b c)) ?_
  have eq :
      CategoryStruct.comp a (biprod.lift
      (leftOpenMap X (inf_le_left : Min.min U V <= U))
      (-(leftOpenMap X (inf_le_right : Min.min U V <= V)))) =
      CategoryStruct.comp (biprod.lift (leftOpenMap X (inf_le_left : Min.min J K <= J))
        (-(leftOpenMap X (inf_le_right : Min.min J K <= K)))) (biprod.map b c) := by
    apply biprod.hom_ext
    next =>
      simp only [Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc, a, b, leftOpenMap, <- CategoryTheory.Functor.map_comp]
      all_goals rfl
    next =>
      simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, a, c, leftOpenMap,
        <- CategoryTheory.Functor.map_comp]
      all_goals rfl
  exact (F.map_comp _ _).symm.trans ((congrArg (fun f => F.map f) eq).trans (F.map_comp _ _))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5400 in
set_option backward.isDefEq.respectTransparency false in
omit [IsProjective X.hom] in
private theorem restrict_lift (h : J <= U) (j : K <= V)
    (l : SideForms X p U V) (w : OnMeeting X U V (OddFiltered X p))
    (lift : filteredImage X p U V w = correctedImage X p hp U V q l) :
    Exists fun r => filteredImage X p J K
      (CategoryStruct.comp (openIn X (inf_le_inf h j)) w) =
      correctedImage X p hp J K (CategoryStruct.comp (openIn X (inf_le_inf h j)) q) r := by
  refine Exists.elim (both_side_map X U V h j) fun m hm =>
    Exists.intro (CategoryStruct.comp m l) ?_
  let i := openIn X (inf_le_inf h j)
  have eq : filteredImage X p J K (CategoryStruct.comp i w) =
      CategoryStruct.comp i (filteredImage X p U V w) := Category.assoc _ _ _
  unfold i at eq
  rw [eq, lift]
  unfold correctedImage
  erw [Preadditive.comp_sub, <- Category.assoc (openIn X (inf_le_inf h j)) q,
    <- Category.assoc (openIn X (inf_le_inf h j)), hm,
    Category.assoc (legA (coverTriangle X J K)) m l]
  rfl

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5400 in
set_option backward.isDefEq.respectTransparency false in
theorem cutOdd_natural (E : Closeds X.left) (le : D <= E) :
    let i : cutOpen X A U E <= cutOpen X A U D :=
      inf_le_inf le_rfl (outside_le X (sup_le_sup le_rfl le))
    let j : cutOpen X A V E <= cutOpen X A V D :=
      inf_le_inf le_rfl (outside_le X (sup_le_sup le_rfl le))
    CategoryStruct.comp (openIn X (inf_le_inf i j)) (cutOdd X p hp U V q A D) =
      cutOdd X p hp U V q A E := by
  dsimp only [cutOdd, restrictOdd, restrictFirst]
  rw [<- Category.assoc, <- Category.assoc, <- Category.assoc, openIn_trans,
    openIn_trans, openIn_trans]

def pullCutLift (w : OnMeeting X (cutOpen X A U D) (cutOpen X A V D) (OddFiltered X p))
    (E : Closeds X.left) (le : D <= E) :
    OnMeeting X (cutOpen X A U E) (cutOpen X A V E) (OddFiltered X p) :=
  let i : cutOpen X A U E <= cutOpen X A U D :=
    inf_le_inf le_rfl (outside_le X (sup_le_sup le_rfl le))
  let j : cutOpen X A V E <= cutOpen X A V D :=
    inf_le_inf le_rfl (outside_le X (sup_le_sup le_rfl le))
  CategoryStruct.comp (openIn X (inf_le_inf i j)) w

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5300 in
omit [IsProjective X.hom] in
private theorem persist_lift (l : SideForms X p U V) (w : OnMeeting X U V (OddFiltered X p))
    (hw : filteredImage X p U V w = correctedImage X p hp U V q l)
    (no : Not (fromSides X U V q)) : persistentFiltered X p U V w := by
  have reject (r : OddReturn X p)
      (ret : CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _) :
      Not (fromSides X U V (CategoryStruct.comp (filteredImage X p U V w) r)) :=
    fun h => no (recover_sides X p hp U V q l w hw r ret h)
  refine And.intro ?_ reject
  intro lift
  refine Exists.elim (odd_retraction X p) fun r hr =>
    Exists.elim lift fun d hd => reject r hr (Exists.intro (CategoryStruct.comp d r) ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun z => CategoryStruct.comp z r) hd)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5700 in
set_option backward.isDefEq.respectTransparency false in
/-- Keep a single filtered lift on one overlap before choosing any
further deletion and before choosing the rational retraction. -/
theorem persist_after_cut
    (l : SideForms X p (cutOpen X A U D) (cutOpen X A V D))
    (w : OnMeeting X (cutOpen X A U D) (cutOpen X A V D) (OddFiltered X p))
    (hw : filteredImage X p (cutOpen X A U D) (cutOpen X A V D) w =
      correctedImage X p hp (cutOpen X A U D) (cutOpen X A V D) (cutOdd X p hp U V q A D) l)
    (E : Closeds X.left) (le : D <= E)
    (no : Not (fromSides X (cutOpen X A U E) (cutOpen X A V E) (cutOdd X p hp U V q A E))) :
    persistentFiltered X p (cutOpen X A U E) (cutOpen X A V E)
      (pullCutLift X p U V A D w E le) := by
  let i : cutOpen X A U E <= cutOpen X A U D :=
    inf_le_inf le_rfl (outside_le X (sup_le_sup le_rfl le))
  let j : cutOpen X A V E <= cutOpen X A V D :=
    inf_le_inf le_rfl (outside_le X (sup_le_sup le_rfl le))
  refine Exists.elim (restrict_lift X p hp _ _ (cutOdd X p hp U V q A D) i j l w hw)
    fun r hr => ?_
  erw [cutOdd_natural X p hp U V q A D E le] at hr
  exact persist_lift X p hp _ _ _ r _ hr no

end
end LegendreTensor.Hodge
