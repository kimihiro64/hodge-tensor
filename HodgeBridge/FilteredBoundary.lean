/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LowerTransition

/-!
# The two comparison triangles and the filtered boundary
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

def lowerTriangle : Triangle (AnalyticDerived X) :=
  (shiftFunctor (Triangle (AnalyticDerived X)) (-1 : Int)).obj
    ((shiftFunctor (Triangle (AnalyticDerived X)) ((2*p : Nat) : Int)).obj
      (DerivedCategory.triangleOfSES (lower_exact X p)))

theorem lower_distinguished :
    Membership.mem (distTriang (AnalyticDerived X)) (lowerTriangle X p) :=
  Triangle.shift_distinguished _ (Triangle.shift_distinguished _
    (DerivedCategory.triangleOfSES_distinguished (lower_exact X p)) _) _

private theorem evenSign :
    Int.negOnePow ((2*p : Nat) : Int) = 1 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Int.negOnePow_two_mul]

theorem shifted_inclusion :
    legA (lowerTriangle X p) = -((oddFunctor X p).map (hodgeFilteredDeRhamInclusion X p)) := by
  let n : Int := ((2*p : Nat) : Int)
  let G := shiftFunctor (AnalyticDerived X) (-1 : Int)
  let F := shiftFunctor (AnalyticDerived X) n
  change HSMul.hSMul (Int.negOnePow (-1))
    (G.map (HSMul.hSMul (Int.negOnePow n)
      (F.map (DerivedCategory.Q.map (hodgeFilteredDeRhamInclusion X p))))) = _
  rw [show Int.negOnePow n = 1 from evenSign p, one_smul]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
  rfl

theorem shifted_projection :
    legB (lowerTriangle X p) = -((oddFunctor X p).map (lowerProjection X p)) := by
  let n : Int := ((2*p : Nat) : Int)
  let G := shiftFunctor (AnalyticDerived X) (-1 : Int)
  let F := shiftFunctor (AnalyticDerived X) n
  change HSMul.hSMul (Int.negOnePow (-1))
    (G.map (HSMul.hSMul (Int.negOnePow n)
      (F.map (DerivedCategory.Q.map (lowerProjection X p))))) = _
  rw [show Int.negOnePow n = 1 from evenSign p, one_smul]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
  rfl

abbrev EvenF := (shiftFunctor (AnalyticDerived X) (1 : Int)).obj (OddFiltered X p)
abbrev EvenD := (shiftFunctor (AnalyticDerived X) (1 : Int)).obj (OddForms X p)

abbrev lowerConnecting : Quiver.Hom (OddLower X p) (EvenF X p) :=
  legC (lowerTriangle X p)

abbrev upInclusion : Quiver.Hom (EvenF X p) (EvenD X p) :=
  (shiftFunctor _ (1 : Int)).map ((oddFunctor X p).map (hodgeFilteredDeRhamInclusion X p))

abbrev upComparison :=
  (shiftFunctor (AnalyticDerived X) (1 : Int)).map (oddComparison X p)

abbrev FromReduced := Quiver.Hom (vertexB (primitiveTriangle X p hp)) (EvenF X p)

/-- Use a single completion of the comparison on the whole space.
The first square controls the obstruction on each side. The second
identifies its image in de Rham cohomology on the union. -/
def relatesBoundary (r : FromReduced X p hp) : Prop :=
  CategoryStruct.comp (legA (primitiveTriangle X p hp)) r =
    CategoryStruct.comp (inv (lowerChange X p hp)) (lowerConnecting X p) /\
  CategoryStruct.comp (legC (primitiveTriangle X p hp).invRotate) (upComparison X p) =
    CategoryStruct.comp r (upInclusion X p)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5300 in
set_option backward.isDefEq.respectTransparency false in
theorem boundary_comparison : Exists fun r => relatesBoundary X p hp r := by
  let S := (primitiveTriangle X p hp).invRotate
  let T := lowerTriangle X p
  have fst : CategoryStruct.comp (legA S) (inv (lowerChange X p hp)) =
      CategoryStruct.comp (oddComparison X p) (legB T) := by
    unfold S T
    rw [signed_change, Preadditive.neg_comp, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, shifted_projection, Preadditive.comp_neg]
    unfold compareLow oddComparison
    rw [CategoryTheory.Functor.map_comp]
  refine Exists.elim (complete_distinguished_triangle_morphism S T.rotate
    (inv_rot_of_distTriang _ (primitive_distinguished X p hp))
    (rot_of_distTriang _ (lower_distinguished X p))
    (oddComparison X p) (inv (lowerChange X p hp)) fst)
    fun r hr => Exists.intro r (And.intro hr.1 ?_)
  have eq : legC T.rotate = upInclusion X p := by
    change -((shiftFunctor _ (1 : Int)).map (legA (lowerTriangle X p))) = _
    rw [shifted_inclusion, CategoryTheory.Functor.map_neg, neg_neg]
  exact hr.2.trans (congrArg (fun b => CategoryStruct.comp r b) eq)

end
end LegendreTensor.Hodge
