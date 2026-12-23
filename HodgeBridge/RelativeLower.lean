/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import GermCarrier

/-!
# Relative lifts of the lower connecting class near one point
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

variable (U W : Opens (TopCat.of (ComplexPoint X))) (y : ComplexPoint X)

abbrev lowerOn := Quiver.Hom (openSource X U) (OddLower X p)
abbrev evenOn := Quiver.Hom (openSource X U) (EvenF X p)

def lowerPair : Triangle (AnalyticDerived X) :=
  (CategoryTheory.Sheaf.pairShortComplex_shortExact
    (J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    (homOfLE (inf_le_left : Min.min U W <= U))).singleTriangle

omit [IsIntegral X.left] [Smooth X.hom] in
theorem lowerPair_distinguished :
    Membership.mem (distTriang (AnalyticDerived X)) (lowerPair X U W) :=
  (CategoryTheory.Sheaf.pairShortComplex_shortExact
    (J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    (homOfLE (inf_le_left : Min.min U W <= U))).singleTriangle_distinguished

/-- A lower lift with support relative to the actual intersection.
It may depend on the neighborhood, but is defined on all of U. -/
def relativeLower (t : evenOn X p U) : Prop :=
  Exists fun z : Quiver.Hom (vertexC (lowerPair X U W)) (OddLower X p) =>
    CategoryStruct.comp (CategoryStruct.comp (legB (lowerPair X U W)) z)
      (lowerConnecting X p) = t

def relativeNear (t : evenOn X p U) : Prop :=
  Exists fun N : Opens (TopCat.of (ComplexPoint X)) =>
    Membership.mem N y /\ relativeLower X p U N t

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
theorem relative_lower_iff (t : evenOn X p U) :
    relativeLower X p U W t <->
      Exists fun z : lowerOn X p U =>
        CategoryStruct.comp z (lowerConnecting X p) = t /\
        CategoryStruct.comp (openIn X (inf_le_left : Min.min U W <= U)) z = 0 := by
  let T := lowerPair X U W
  have good := lowerPair_distinguished X U W
  constructor
  next =>
    intro h
    refine Exists.elim h fun z hz =>
      Exists.intro (CategoryStruct.comp (legB T) z) (And.intro hz ?_)
    change CategoryStruct.comp (legA T) (CategoryStruct.comp (legB T) z) = 0
    rw [<- Category.assoc, triZeroAB T good, zero_comp]
  next =>
    intro h
    refine Exists.elim h fun z hz => Exists.elim (coverExact T good z hz.2)
      fun f hf => Exists.intro f ?_
    exact (congrArg (fun m => CategoryStruct.comp m (lowerConnecting X p)) hf.symm).trans hz.1

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
include hp in
/-- Lower cohomology in degree 2p-1 vanishes after shrinking at a
point of its domain. Here the even shift is applied first. -/
theorem lower_zero_near (z : lowerOn X p U) (hy : Membership.mem U y) :
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) => Membership.mem V y /\
    Exists fun h : V <= U => CategoryStruct.comp (openIn X h) z = 0 := by
  let K := lowerForms X p
  let n : Int := ((2*p : Nat) : Int)
  let T := shiftFunctor (AnalyticComplex X) n
  let F := shiftFunctor (AnalyticDerived X) (-1 : Int)
  let M := (shiftFunctor (AnalyticComplex X) (-1 : Int)).obj (T.obj K)
  let i := (DerivedCategory.Q.commShiftIso (-1 : Int)).inv.app (T.obj K)
  let j := F.map ((DerivedCategory.Q.commShiftIso n).inv.app K)
  have zero : IsZero (M.X 0) := by
    change IsZero (K.X (0 + -1 + n))
    exact lower_high_zero X p _ (by unfold n; omega)
  let k := CategoryStruct.comp j i
  refine Exists.elim (locally_zero_arrow X U y M zero (CategoryStruct.comp z k) hy)
    fun V hv => Exists.elim hv.2 fun h hh =>
    Exists.intro V (And.intro hv.1 (Exists.intro h ?_))
  apply (cancel_mono k).mp
  erw [zero_comp, Category.assoc]
  exact hh

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
omit [IsIntegral X.left] [Smooth X.hom] in
theorem openIn_trans {B C D : Opens (TopCat.of (ComplexPoint X))}
    (i : B <= C) (j : C <= D) :
    CategoryStruct.comp (openIn X i) (openIn X j) = openIn X (i.trans j) := by
  unfold openIn
  erw [<- CategoryTheory.Functor.map_comp, <- CategoryTheory.Functor.map_comp]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5100 in
theorem relative_inside (e : ReducedInput X p) (r : FromReduced X p hp)
    (hr : relatesBoundary X p hp r) (a : LowerInput X p hp U)
    (ha : isPrimitive X p hp U e a) (hy : Membership.mem U y) :
    relativeNear X p U y (fromPrimitive X p hp U e r) := by
  let z := -(lowerReading X p hp U a)
  have value : CategoryStruct.comp z (lowerConnecting X p) = fromPrimitive X p hp U e r := by
    unfold z
    rw [Preadditive.neg_comp, reading_boundary X p hp U e r a hr ha, neg_neg]
  refine Exists.elim (lower_zero_near X p hp U y z hy) fun V hv =>
    Exists.elim hv.2 fun h hh => Exists.intro V (And.intro hv.1
      ((relative_lower_iff X p U V _).mpr (Exists.intro z (And.intro value ?_))))
  let j : Min.min U V <= V := inf_le_right
  rw [show openIn X (inf_le_left : Min.min U V <= U) =
    CategoryStruct.comp (openIn X j) (openIn X h) from (openIn_trans X j h).symm,
    Category.assoc, hh, comp_zero]

end
end LegendreTensor.Hodge
