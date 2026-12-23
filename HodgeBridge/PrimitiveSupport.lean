/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Topology.Sheaves.MayerVietoris
import OpenPrimitive

/-!
# The analytic gluing problem on the two actual opens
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
local macro "completeFirst" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated "complete_distinguished_triangle_morphism\u2081")

variable (U V : Opens (TopCat.of (ComplexPoint X)))

abbrev openIn {W Z : Opens (TopCat.of (ComplexPoint X))} (h : W <= Z) :=
  (DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0).map
    ((siteFree X).map (homOfLE h))

omit [IsIntegral X.left] [Smooth X.hom] in
theorem openArrow_natural {W Z : Opens (TopCat.of (ComplexPoint X))} (h : W <= Z) :
    CategoryStruct.comp (openIn X h) (openArrow X Z) = openArrow X W := by
  unfold openArrow openGenerator openIn
  erw [<- Category.assoc, <- CategoryTheory.Functor.map_comp,
    <- Category.assoc, <- CategoryTheory.Functor.map_comp]
  all_goals rfl

theorem analyticOn_natural {W Z : Opens (TopCat.of (ComplexPoint X))} (h : W <= Z)
    (e : ReducedInput X p) :
    CategoryStruct.comp (openIn X h) (analyticOn X p hp Z e) =
      analyticOn X p hp W e := by
  let y := reducedReading X p (2*p : Nat) e
  exact (Category.assoc (openIn X h) (openArrow X Z) y).symm.trans
    (congrArg (fun k => CategoryStruct.comp k y) (openArrow_natural X h))

def coverTriangle : Triangle (AnalyticDerived X) :=
  (_root_.Opens.mayerVietorisSquare U V).shortComplex_shortExact.singleTriangle

omit [IsIntegral X.left] [Smooth X.hom] in
theorem cover_distinguished :
    Membership.mem (distTriang (AnalyticDerived X)) (coverTriangle X U V) :=
  (_root_.Opens.mayerVietorisSquare U V).shortComplex_shortExact.singleTriangle_distinguished

abbrev onBoth (a : LowerInput X p hp U) (b : LowerInput X p hp V) :
    Quiver.Hom (vertexB (coverTriangle X U V)) (vertexA (primitiveTriangle X p hp)) :=
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  CategoryStruct.comp (F.map (biprod.fst (X := openFree X U) (Y := openFree X V))) a +
    CategoryStruct.comp (F.map (biprod.snd (X := openFree X U) (Y := openFree X V))) b

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
theorem both_restrict (e : ReducedInput X p)
    (a : LowerInput X p hp U) (b : LowerInput X p hp V)
    (ha : isPrimitive X p hp U e a) (hb : isPrimitive X p hp V e b) :
    CategoryStruct.comp (legB (coverTriangle X U V)) (analyticOn X p hp (Max.max U V) e) =
      CategoryStruct.comp (onBoth X p hp U V a b) (legA (primitiveTriangle X p hp)) := by
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  let i := (siteFree X).map (homOfLE (le_sup_left : U <= Max.max U V))
  let j := (siteFree X).map (homOfLE (le_sup_right : V <= Max.max U V))
  have eq : legB (coverTriangle X U V) =
      CategoryStruct.comp (F.map (biprod.fst (X := openFree X U) (Y := openFree X V))) (F.map i) +
      CategoryStruct.comp (F.map (biprod.snd (X := openFree X U) (Y := openFree X V))) (F.map j) := by
    rw [<- CategoryTheory.Functor.map_comp, <- CategoryTheory.Functor.map_comp,
      <- CategoryTheory.Functor.map_add]
    change F.map (biprod.desc i j) = _
    apply congrArg F.map
    apply biprod.hom_ext' <;> simp
  have ei : CategoryStruct.comp (F.map i) (analyticOn X p hp (Max.max U V) e) =
      analyticOn X p hp U e := analyticOn_natural X p hp le_sup_left e
  have ej : CategoryStruct.comp (F.map j) (analyticOn X p hp (Max.max U V) e) =
      analyticOn X p hp V e := analyticOn_natural X p hp le_sup_right e
  unfold isPrimitive at ha hb
  rw [eq]
  unfold onBoth
  simp only [Preadditive.add_comp, Category.assoc, ha, hb, ei, ej]
  rfl

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the intersection the first map of the cover triangle
takes the signed difference of these particular primitives. -/
theorem both_difference (a : LowerInput X p hp U) (b : LowerInput X p hp V) :
    CategoryStruct.comp (legA (coverTriangle X U V)) (onBoth X p hp U V a b) =
      CategoryStruct.comp (openIn X (inf_le_left : Min.min U V <= U)) a -
      CategoryStruct.comp (openIn X (inf_le_right : Min.min U V <= V)) b := by
  let F := DerivedCategory.singleFunctor (AnalyticAdditiveSheaf X) 0
  let i := (siteFree X).map (homOfLE (inf_le_left : Min.min U V <= U))
  let j := (siteFree X).map (homOfLE (inf_le_right : Min.min U V <= V))
  change CategoryStruct.comp (F.map (biprod.lift i (-j)))
    (CategoryStruct.comp (F.map (biprod.fst (X := openFree X U) (Y := openFree X V))) a +
      CategoryStruct.comp (F.map (biprod.snd (X := openFree X U) (Y := openFree X V))) b) =
        CategoryStruct.comp (F.map i) a - CategoryStruct.comp (F.map j) b
  rw [Preadditive.comp_add, <- Category.assoc, <- CategoryTheory.Functor.map_comp,
    biprod.lift_fst, <- Category.assoc, <- CategoryTheory.Functor.map_comp,
    biprod.lift_snd, CategoryTheory.Functor.map_neg, Preadditive.neg_comp, sub_eq_add_neg]

/-- The target of q is rational cohomology in degree 2p shifted
back once. Keep the actual shift isomorphism in the last square. -/
abbrev OverlapInput :=
  Quiver.Hom (openSource X (Min.min U V)) (vertexA (primitiveTriangle X p hp).invRotate)

def comparesPrimitives (e : ReducedInput X p)
    (a : LowerInput X p hp U) (b : LowerInput X p hp V)
    (q : OverlapInput X p hp U V) : Prop :=
  (CategoryStruct.comp (openIn X (inf_le_left : Min.min U V <= U)) a -
    CategoryStruct.comp (openIn X (inf_le_right : Min.min U V <= V)) b =
      CategoryStruct.comp q (legA (primitiveTriangle X p hp).invRotate)) /\
  CategoryStruct.comp (legC (coverTriangle X U V)) ((shiftFunctor _ (1 : Int)).map q) =
    CategoryStruct.comp (analyticOn X p hp (Max.max U V) e)
      (legC (primitiveTriangle X p hp).invRotate)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4900 in
/-- One rational transition witnesses both squares, for every
choice of the two lower-form lifts of this very same reduced input. -/
theorem compare_primitives (e : ReducedInput X p)
    (a : LowerInput X p hp U) (b : LowerInput X p hp V)
    (ha : isPrimitive X p hp U e a) (hb : isPrimitive X p hp V e b) :
    Exists fun q => comparesPrimitives X p hp U V e a b q := by
  let S := coverTriangle X U V
  let T := (primitiveTriangle X p hp).invRotate
  refine Exists.elim (completeFirst S T (cover_distinguished X U V)
    (inv_rot_of_distTriang _ (primitive_distinguished X p hp))
    (onBoth X p hp U V a b) (analyticOn X p hp (Max.max U V) e)
    (both_restrict X p hp U V e a b ha hb)) fun q hq =>
    Exists.intro q (And.intro ?_ hq.2)
  exact (both_difference X p hp U V a b).symm.trans hq.1

end
end LegendreTensor.Hodge
