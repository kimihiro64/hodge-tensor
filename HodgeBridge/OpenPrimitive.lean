/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import DerivedOpen

/-!
# Lower-form primitives on the same analytic open as the rational period
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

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
local macro "vertexA" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2081")
local macro "vertexB" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "obj\u2082")
local macro "triNull" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated "comp_distTriang_mor_zero\u2081\u2082")
local macro "triMiddle" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "coyoneda_exact\u2082")

abbrev ReducedInput :=
  Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int))

/-- The two inverse rotations put lower forms, reduced forms and
rational constants in this order, with the connecting arrow second. -/
def primitiveTriangle : Triangle (AnalyticDerived X) :=
  (shiftFunctor (Triangle (AnalyticDerived X)) ((2*p : Nat) : Int)).obj
    (DerivedCategory.triangleOfSES (reduced_exact X p hp)).invRotate.invRotate

theorem primitive_distinguished :
    Membership.mem (distTriang (AnalyticDerived X)) (primitiveTriangle X p hp) := by
  have h := DerivedCategory.triangleOfSES_distinguished (reduced_exact X p hp)
  exact Pretriangulated.Triangle.shift_distinguished _
    (inv_rot_of_distTriang _ (inv_rot_of_distTriang _ h)) _

variable (U : Opens (TopCat.of (ComplexPoint X))) (e : ReducedInput X p)

/-- This restriction is performed on the reduced analytic class itself. -/
def analyticOn : Quiver.Hom (openSource X U) (vertexB (primitiveTriangle X p hp)) :=
  CategoryStruct.comp (openArrow X U) (reducedReading X p (2*p : Nat) e)

abbrev LowerInput := Quiver.Hom (openSource X U) (vertexA (primitiveTriangle X p hp))

def isPrimitive (a : LowerInput X p hp U) : Prop :=
  CategoryStruct.comp a (legA (primitiveTriangle X p hp)) = analyticOn X p hp U e

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4400 in
theorem analytic_boundary :
    CategoryStruct.comp (analyticOn X p hp U e) (legB (primitiveTriangle X p hp)) =
    CategoryStruct.comp (openArrow X U) (derivedReading X _ (2*p : Nat)
      (reducedBoundary X p hp (2*p : Nat) e)) := by
  let n : Int := ((2*p : Nat) : Int)
  let T := (DerivedCategory.triangleOfSES (reduced_exact X p hp)).invRotate
  have sign : Int.negOnePow n = 1 := by
    unfold n
    rw [Nat.cast_mul, Nat.cast_ofNat, Int.negOnePow_two_mul]
  have step : legB (primitiveTriangle X p hp) = (shiftFunctor _ n).map (legA T) := by
    change HSMul.hSMul (Int.negOnePow n) ((shiftFunctor _ n).map (legA T)) = _
    rw [sign, one_smul]
  rw [step]
  let g := (shiftFunctor _ n).map (legA T)
  let a := reducedReading X p (2*p : Nat) e
  let E := derivedReading X (constantFieldSheafComplexInt Rat X) (2*p : Nat)
  exact (Category.assoc (openArrow X U) a g).trans
    (congrArg (fun f => CategoryStruct.comp (openArrow X U) f)
      (E.apply_symm_apply (CategoryStruct.comp a g)).symm)

variable [IsProjective X.hom]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4800 in
/-- A primitive exists precisely when every period on the open is zero. -/
theorem quiet_iff_primitive :
    quietOn X p (reducedBetti X p hp e) U <->
      Exists fun a => isPrimitive X p hp U e a := by
  rw [quiet_open_iff, reducedBetti, open_comparison_zero, <- analytic_boundary]
  have good := primitive_distinguished X p hp
  constructor
  next =>
    intro h
    refine Exists.elim (triMiddle _ good _ h) fun a ha => Exists.intro a ha.symm
  next =>
    intro h
    refine Exists.elim h fun a ha => ?_
    unfold isPrimitive at ha
    rw [<- ha, Category.assoc, triNull _ good, comp_zero]
    rfl

set_option maxHeartbeats 1400000 in
/-- This local existence theorem applies to the chosen representative,
without replacing it by another lift of the same rational class. -/
theorem chart_primitive [ContractibleSpace U] :
    Exists fun a => isPrimitive X p hp U e a := by
  apply (quiet_iff_primitive X p hp U e).mp
  have ctr : ContractibleSpace (TopCat.of U) := inferInstanceAs (ContractibleSpace U)
  have ex := singularChainComplex_exactAt_of_contractible Rat (TopCat.of U) (2*p)
    (by omega)
  have z : IsZero (Homology Rat (TopCat.of U) (2*p)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex
  have sub : Subsingleton (OpenGroup (2*p) U) := ModuleCat.isZero_iff_subsingleton.mp z
  intro d
  rw [sub.elim d 0, map_zero]
  exact map_zero (rationalPeriod X p (reducedBetti X p hp e))

end
end LegendreTensor.Hodge
