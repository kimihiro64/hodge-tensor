/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PrimitiveSupport

/-!
# Specializing one analytic transition to a smaller part of a chart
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
local macro "zeroCycle" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated "comp_distTriang_mor_zero\u2083\u2081")

local macro "triMiddle" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "coyoneda_exact\u2082")

variable (U V : Opens (TopCat.of (ComplexPoint X))) {J : Opens (TopCat.of (ComplexPoint X))}

private abbrev openMap {W Z : Opens (TopCat.of (ComplexPoint X))} (h : W <= Z) :=
  (siteFree X).map (homOfLE h)

private abbrev coverRow := (_root_.Opens.mayerVietorisSquare U V).shortComplex

private def coverMap (h : J <= V) :
    Quiver.Hom (coverRow X U J) (coverRow X U V) := by
  let a := openMap X (inf_le_inf (le_refl U) h)
  let b := openMap X (le_refl U)
  let c := openMap X h
  let d := openMap X (sup_le_sup (le_refl U) h)
  refine ShortComplex.homMk a (biprod.map b c) d ?_ ?_
  next =>
    change CategoryStruct.comp a (biprod.lift
      (openMap X (inf_le_left : Min.min U V <= U))
      (-(openMap X (inf_le_right : Min.min U V <= V)))) =
      CategoryStruct.comp (biprod.lift (openMap X (inf_le_left : Min.min U J <= U))
        (-(openMap X (inf_le_right : Min.min U J <= J)))) (biprod.map b c)
    apply biprod.hom_ext
    next =>
      simp only [Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc, a, b, openMap, <- CategoryTheory.Functor.map_comp]
      all_goals rfl
    next =>
      simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, a, c, openMap,
        <- CategoryTheory.Functor.map_comp]
      all_goals rfl
  next =>
    change CategoryStruct.comp (biprod.map b c) (biprod.desc
      (openMap X (le_sup_left : U <= Max.max U V))
      (openMap X (le_sup_right : V <= Max.max U V))) =
      CategoryStruct.comp (biprod.desc (openMap X (le_sup_left : U <= Max.max U J))
        (openMap X (le_sup_right : J <= Max.max U J))) d
    apply biprod.hom_ext'
    next =>
      simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_desc, b, d, openMap,
        <- CategoryTheory.Functor.map_comp]
      all_goals rfl
    next =>
      simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.inr_desc, c, d, openMap,
        <- CategoryTheory.Functor.map_comp]
      all_goals rfl

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem cover_boundary_natural (h : J <= V) :
    CategoryStruct.comp (legC (coverTriangle X U J))
      ((shiftFunctor _ (1 : Int)).map (openIn X (inf_le_inf (le_refl U) h))) =
    CategoryStruct.comp (openIn X (sup_le_sup (le_refl U) h))
      (legC (coverTriangle X U V)) := by
  let m := ShortComplex.ShortExact.singleTriangle.map
    (_root_.Opens.mayerVietorisSquare U J).shortComplex_shortExact
    (_root_.Opens.mayerVietorisSquare U V).shortComplex_shortExact (coverMap X U V h)
  exact lastSquare m

variable (e : ReducedInput X p) (a : LowerInput X p hp U) (b : LowerInput X p hp V)
    (q : OverlapInput X p hp U V)

/-- The rational transition splits after restriction to the smaller
intersection. Its two pieces can be chosen after the shrinking. -/
def splitsOver (h : J <= V) : Prop :=
  Exists fun r : Quiver.Hom (vertexB (coverTriangle X U J))
      (vertexA (primitiveTriangle X p hp).invRotate) =>
    CategoryStruct.comp (openIn X (inf_le_inf (le_refl U) h)) q =
      CategoryStruct.comp (legA (coverTriangle X U J)) r

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5100 in
set_option backward.isDefEq.respectTransparency false in
theorem split_kills_boundary (h : J <= V) (split : splitsOver X p hp U V q h) :
    CategoryStruct.comp (openIn X (sup_le_sup (le_refl U) h))
      (CategoryStruct.comp (legC (coverTriangle X U V)) ((shiftFunctor _ (1 : Int)).map q)) =
        0 := by
  refine Exists.elim split fun r hr => ?_
  rw [<- Category.assoc, <- cover_boundary_natural X U V h, Category.assoc,
    <- CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_comp,
    <- Category.assoc, zeroCycle _ (cover_distinguished X U J), zero_comp]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4800 in
set_option backward.isDefEq.respectTransparency false in
theorem split_primitive (comp : comparesPrimitives X p hp U V e a b q)
    (h : J <= V) (split : splitsOver X p hp U V q h) :
    Exists fun c => isPrimitive X p hp (Max.max U J) e c := by
  have zero := split_kills_boundary X p hp U V q h split
  rw [comp.2, <- Category.assoc, analyticOn_natural] at zero
  let T := primitiveTriangle X p hp
  have kill : CategoryStruct.comp (analyticOn X p hp (Max.max U J) e) (legB T) = 0 := by
    let j := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv.app (vertexC T)
    apply (cancel_mono j).mp
    rw [Category.assoc, zero_comp]
    exact zero
  refine Exists.elim (triMiddle _ (primitive_distinguished X p hp) _ kill)
    fun d hd => Exists.intro d hd.symm

variable [IsProjective X.hom]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4600 in
/-- Even a split chosen after the open is known would kill the
entire period there. Keep the original quiet region on both sides. -/
theorem split_quiet (comp : comparesPrimitives X p hp U V e a b q)
    (h : J <= V) (split : splitsOver X p hp U V q h) :
    quietOn X p (reducedBetti X p hp e) (Max.max J U) := by
  rw [sup_comm]
  exact (quiet_iff_primitive X p hp _ e).mpr
    (split_primitive X p hp U V e a b q comp h split)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5100 in
theorem charged_nonsplit (comp : comparesPrimitives X p hp U V e a b q)
    (h : J <= V) (u : PeriodDomain X p)
    (one : rationalPeriod X p (reducedBetti X p hp e) u = 1)
    (lift : carriesUnit X p U u J) :
    Not (splitsOver X p hp U V q h) := by
  intro split
  refine Exists.elim lift fun c hc => ?_
  have vanish := split_quiet X p hp U V e a b q comp h split c
  exact one_ne_zero (one.symm.trans ((congrArg (rationalPeriod X p (reducedBetti X p hp e)) hc.symm).trans vanish))

/-- Compare the actual difference of the two primitives with a
rational correction coming from the two separate open sets. -/
def matchedLower (h : J <= V)
    (r : Quiver.Hom (vertexB (coverTriangle X U J))
      (vertexA (primitiveTriangle X p hp).invRotate)) : Prop :=
  CategoryStruct.comp (openIn X (inf_le_inf (le_refl U) h))
    (CategoryStruct.comp (openIn X (inf_le_left : Min.min U V <= U)) a -
      CategoryStruct.comp (openIn X (inf_le_right : Min.min U V <= V)) b) =
    CategoryStruct.comp (CategoryStruct.comp (legA (coverTriangle X U J)) r)
      (legA (primitiveTriangle X p hp).invRotate)

/-- The remaining rational overlap class must be checked even
if the lower-form difference has been matched exactly. -/
def oddRemainder (r : OverlapInput X p hp U V) : Prop :=
  CategoryStruct.comp r (legA (primitiveTriangle X p hp).invRotate) = 0 /\
    Not (Exists fun l : Quiver.Hom (vertexB (coverTriangle X U V))
      (vertexA (primitiveTriangle X p hp).invRotate) =>
      CategoryStruct.comp (legA (coverTriangle X U V)) l = r)

def oddCorrection (h : J <= V)
    (r : Quiver.Hom (vertexB (coverTriangle X U J))
      (vertexA (primitiveTriangle X p hp).invRotate)) : OverlapInput X p hp U J :=
  @Sub.sub (OverlapInput X p hp U J) _
    (CategoryStruct.comp (openIn X (inf_le_inf (le_refl U) h)) q)
    (CategoryStruct.comp (legA (coverTriangle X U J)) r)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5100 in
set_option backward.isDefEq.respectTransparency false in
omit [IsProjective X.hom] in
theorem remainder_of_match (comp : comparesPrimitives X p hp U V e a b q)
    (h : J <= V) (no : Not (splitsOver X p hp U V q h))
    (r : Quiver.Hom (vertexB (coverTriangle X U J))
      (vertexA (primitiveTriangle X p hp).invRotate))
    (matchLow : matchedLower X p hp U V a b h r) :
    oddRemainder X p hp U J (oddCorrection X p hp U V q h r) := by
  unfold oddCorrection
  constructor
  next =>
    unfold matchedLower at matchLow
    erw [comp.1, <- Category.assoc] at matchLow
    erw [Preadditive.sub_comp, matchLow, sub_self]
  next =>
    intro ex
    refine Exists.elim ex fun l hl => no (Exists.intro (l+r) ?_)
    erw [Preadditive.comp_add, hl, sub_add_cancel]

end
end LegendreTensor.Hodge
