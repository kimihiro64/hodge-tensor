/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BoundaryRestriction

/-!
# Exact singular readings of a derived boundary on a deleted chart
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (B C : PatchOpen X) (q : OnMeeting X B C (OddRational X p))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
/-- Factor evaluation first through the relative group of the union
modulo C, then through the boundary on B. The second factorization
uses the other vanishing and survives cuts that puncture the chart. -/
theorem boundary_reader :
    Exists fun u => overlapReading p hp C B (boundaryPeriod X p B C q) u := by
  let i : C <= Max.max B C := le_sup_right
  let j : B <= Max.max B C := le_sup_left
  let P := nestedPair i
  let Q := cutPair B C
  let m := cutMap i j
  let g := (relativeHomologyProjection Rat P (2*p)).hom
  let F := boundaryPeriod X p B C q
  have side := boundaryPeriod_sides X p B C q
  have mem : Membership.mem (LinearMap.range g.dualMap) F := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro d hd
    refine Exists.elim ((relativeProjection_eq_zero_iff P _ d).mp hd) fun x hx => ?_
    exact (congrArg F hx.symm).trans (side.2 x)
  refine Exists.elim mem fun f hf => ?_
  let L := f.comp (relativeHomologyMap Rat (2*p) m)
  have hit : Membership.mem (LinearMap.range (lowerBoundary Q p hp).dualMap) L := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro a ha
    refine Exists.elim ((lowerBoundary_zero_iff Q p hp a).mp ha) fun x hx => ?_
    refine (congrArg L hx.symm).trans ?_
    exact (congrArg f (relativeProjection_natural m (2*p) x)).trans
      ((DFunLike.congr_fun hf (openHomologyMap (2*p) j x)).trans (side.1 x))
  refine Exists.elim hit fun u hu => Exists.intro u ?_
  intro w d h
  refine Exists.elim h fun a ha => ?_
  have eq : relativeHomologyMap Rat (2*p) m a = g d := ha.2
  exact (congrArg u ha.1.symm).trans ((DFunLike.congr_fun hu a).trans
    ((congrArg f eq).trans (DFunLike.congr_fun hf d)))

/-- Choose the functional before the eventual level, cycle or deletion.
Only its values on matched boundaries are determined. -/
def oddPeriod := (boundary_reader X p hp B C q).choose

theorem oddPeriod_match :
    overlapReading p hp C B (boundaryPeriod X p B C q) (oddPeriod X p hp B C q) :=
  (boundary_reader X p hp B C q).choose_spec

variable (R : PatchOpen X)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4800 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem match_chart (le : R <= C)
    (w : OpenGroup (2*p-1) (Min.min B R)) (d : OpenGroup (2*p) (Max.max B R))
    (h : matched p hp R B w d) :
    matched p hp C B (openHomologyMap (2*p-1) (inf_le_inf le_rfl le) w)
      (openHomologyMap (2*p) (sup_le_sup le_rfl le) d) := by
  let Y := TopCat.of (ComplexPoint X)
  let i : C <= Max.max B C := le_sup_right
  let j : R <= Max.max B R := le_sup_right
  let m : Quiver.Hom (cutPair B R) (cutPair B C) :=
    openInclusionPairMap Y (homOfLE inf_le_left) (homOfLE inf_le_left)
      (homOfLE le_rfl) (homOfLE (inf_le_inf le_rfl le))
  let r : Quiver.Hom (nestedPair j) (nestedPair i) :=
    openInclusionPairMap Y (homOfLE i) (homOfLE j)
      (homOfLE (sup_le_sup le_rfl le)) (homOfLE le)
  refine Exists.elim h fun c hc =>
    Exists.intro (relativeHomologyMap Rat (2*p) m c) (And.intro ?_ ?_)
  next =>
    rw [<- hc.1]
    exact (boundary_map m p hp c).symm
  next =>
    have eq : CategoryStruct.comp m (cutMap i le_sup_left) =
        CategoryStruct.comp (cutMap j le_sup_left) r := rfl
    have e : relativeHomologyMap Rat (2*p) (cutMap j le_sup_left) c =
        (relativeHomologyProjection Rat (nestedPair j) (2*p)).hom d := hc.2
    change relativeHomologyMap Rat (2*p) (cutMap i le_sup_left)
      (relativeHomologyMap Rat (2*p) m c) = _
    rw [<- LinearMap.comp_apply, <- relativeHomologyMap_comp, eq,
      relativeHomologyMap_comp, LinearMap.comp_apply, e]
    exact relativeProjection_natural r _ d

end
end LegendreTensor.Hodge
