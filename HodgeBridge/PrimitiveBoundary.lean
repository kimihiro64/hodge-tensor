/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredBoundary

/-!
# The actual filtered restriction, before any choice of complex corrections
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

variable (U : Opens (TopCat.of (ComplexPoint X))) (e : ReducedInput X p)
    (r : FromReduced X p hp)

def fromPrimitive : Quiver.Hom (openSource X U) (EvenF X p) :=
  CategoryStruct.comp (analyticOn X p hp U e) r

def onFiltered (s : FilteredSource X p) : Quiver.Hom (openSource X U) (EvenF X p) :=
  CategoryStruct.comp (CategoryStruct.comp (openArrow X U)
    (derivedReading X _ (2*p : Nat) s))
    ((shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv.app _)

def onDeRham (d : DeRhamHypercohomology X (2*p : Nat)) :
    Quiver.Hom (openSource X U) (EvenD X p) :=
  CategoryStruct.comp (CategoryStruct.comp (openArrow X U)
    (derivedReading X _ (2*p : Nat) d))
    ((shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv.app _)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5400 in
set_option backward.isDefEq.respectTransparency false in
theorem onFiltered_map (s : FilteredSource X p) :
    CategoryStruct.comp (onFiltered X p U s) (upInclusion X p) =
      onDeRham X p U (filteredToDeRhamCohomology X p (2*p : Nat) s) := by
  let F := shiftFunctor (AnalyticDerived X) ((2*p : Nat) : Int)
  let i := F.map (DerivedCategory.Q.map (hodgeFilteredDeRhamInclusion X p))
  let b := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv
  have nat : CategoryStruct.comp (b.app _) (upInclusion X p) =
      CategoryStruct.comp i (b.app _) := (b.naturality i).symm
  change _ = onDeRham X p U
    (hypercohomologyMap X (hodgeFilteredDeRhamInclusion X p) (2*p : Nat) s)
  unfold onFiltered onDeRham
  erw [derivedReading_map, Category.assoc, nat]
  simp only [Category.assoc]
  rfl

set_option maxHeartbeats 950000 in
set_option maxRecDepth 5200 in
private theorem deRham_boundary :
    fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e) =
      hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt Rat X) (2*p : Nat)
        (reducedBoundary X p hp (2*p : Nat) e) := by
  let E := hypercohomologyAddEquivConstantCohomology Rat X (2*p)
  let d := reducedBoundary X p hp (2*p : Nat) e
  exact congrArg (hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt Rat X) (2*p : Nat))
    (E.symm_apply_apply d)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 5000 in
private theorem primitive_to_comparison (hr : relatesBoundary X p hp r) :
    CategoryStruct.comp (fromPrimitive X p hp U e r) (upInclusion X p) =
      CategoryStruct.comp (CategoryStruct.comp (openArrow X U)
        (derivedReading X _ (2*p : Nat) (reducedBoundary X p hp (2*p : Nat) e)))
        (CategoryStruct.comp
          ((shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv.app
            (vertexC (primitiveTriangle X p hp))) (upComparison X p)) := by
  let P := primitiveTriangle X p hp
  let b := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv
  have triangle : legC P.invRotate = CategoryStruct.comp (legB P) (b.app (vertexC P)) := rfl
  unfold fromPrimitive
  let a := analyticOn X p hp U e
  let c := upComparison X p
  let j := b.app (vertexC P)
  have edge : CategoryStruct.comp r (upInclusion X p) =
      CategoryStruct.comp (legB P) (CategoryStruct.comp j c) :=
    hr.2.symm.trans ((congrArg (fun m => CategoryStruct.comp m c) triangle).trans
      (Category.assoc (legB P) j c))
  exact (Category.assoc a r _).trans
    ((congrArg (fun m => CategoryStruct.comp a m) edge).trans
      ((Category.assoc a (legB P) (CategoryStruct.comp j c)).symm.trans
        (congrArg (fun m => CategoryStruct.comp m (CategoryStruct.comp j c))
          (analytic_boundary X p hp U e))))

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
/-- The boundary comparison evaluates to the actual de Rham image
of the rational class, with the shift isomorphisms retained. -/
theorem fromPrimitive_map (hr : relatesBoundary X p hp r) :
    CategoryStruct.comp (fromPrimitive X p hp U e r) (upInclusion X p) =
      onDeRham X p U (fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e)) := by
  let F := shiftFunctor (AnalyticDerived X) ((2*p : Nat) : Int)
  let i := F.map (DerivedCategory.Q.map (fieldToHolomorphicDeRhamComplexInt Rat X))
  let b := (shiftEquiv (AnalyticDerived X) (1 : Int)).counitIso.inv
  let f := openArrow X U
  let w := reducedBoundary X p hp (2*p : Nat) e
  let d := derivedReading X _ (2*p : Nat) w
  let Y := F.obj (DerivedCategory.Q.obj (constantFieldSheafComplexInt Rat X))
  let Z := F.obj (DerivedCategory.Q.obj (holomorphicDeRhamComplexInt X))
  have nat : CategoryStruct.comp (b.app Y) (upComparison X p) =
      CategoryStruct.comp i (b.app Z) := (b.naturality i).symm
  have action : CategoryStruct.comp d i = derivedReading X _ (2*p : Nat)
      (fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e)) :=
    (derivedReading_map X (fieldToHolomorphicDeRhamComplexInt Rat X) (2*p : Nat) w).symm.trans
      (congrArg (derivedReading X _ (2*p : Nat)) (deRham_boundary X p hp e).symm)
  refine (primitive_to_comparison X p hp U e r hr).trans ?_
  exact (congrArg (fun m => CategoryStruct.comp (CategoryStruct.comp f d) m) nat).trans
    ((Category.assoc (CategoryStruct.comp f d) i (b.app Z)).symm.trans
      (congrArg (fun m => CategoryStruct.comp m (b.app Z))
        ((Category.assoc f d i).trans (congrArg (fun m => CategoryStruct.comp f m) action))))

variable (V : Opens (TopCat.of (ComplexPoint X))) (a : LowerInput X p hp U)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5100 in
set_option backward.isDefEq.respectTransparency false in
/-- The only possibly nonzero side obstruction is fixed by the
chosen input. The primitive cannot change this reading. -/
theorem reading_boundary (hr : relatesBoundary X p hp r)
    (ha : isPrimitive X p hp U e a) :
    CategoryStruct.comp (lowerReading X p hp U a) (lowerConnecting X p) =
      -(fromPrimitive X p hp U e r) := by
  unfold isPrimitive at ha
  unfold lowerReading fromPrimitive
  erw [Preadditive.neg_comp, Category.assoc, <- hr.1, <- Category.assoc, ha]

set_option maxHeartbeats 1200000 in
theorem fromPrimitive_natural (h : V <= U) :
    CategoryStruct.comp (openIn X h) (fromPrimitive X p hp U e r) =
      fromPrimitive X p hp V e r := by
  unfold fromPrimitive
  rw [<- Category.assoc, analyticOn_natural]

end
end LegendreTensor.Hodge
