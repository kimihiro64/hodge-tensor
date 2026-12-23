/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PrimitiveSupport

/-!
# Local vanishing of the reduced analytic input in positive codimension
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

open HomologicalComplex

variable (X : CycleBase) (U : Opens (TopCat.of (ComplexPoint X))) (x : ComplexPoint X)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
private theorem local_section {M : AnalyticAdditiveSheaf X}
    (f : Quiver.Hom M (openFree X U)) [Epi f] (hx : Membership.mem U x) :
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) => Membership.mem V x /\
    Exists fun h : V <= U => Exists fun g : Quiver.Hom (openFree X V) M =>
      CategoryStruct.comp g f = (siteFree X).map (homOfLE h) := by
  let t := CategoryTheory.Sheaf.freeAbelianSheafHomAddEquiv U (openFree X U)
    (CategoryStruct.id _)
  have sur := (TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance
  refine Exists.elim ((TopCat.Presheaf.isLocallySurjective_iff f.hom).mp sur U t x hx)
    fun V hv => Exists.elim hv fun h hs => Exists.elim hs.1 fun w hw =>
    Exists.intro V (And.intro hs.2 (Exists.intro h
      (Exists.intro ((CategoryTheory.Sheaf.freeAbelianSheafHomAddEquiv V M).symm w) ?_)))
  apply (CategoryTheory.Sheaf.freeAbelianSheafHomAddEquiv V (openFree X U)).injective
  erw [CategoryTheory.Sheaf.freeAbelianSheafHomAddEquiv_comp, AddEquiv.apply_symm_apply]
  exact hw.trans ((CategoryTheory.Sheaf.freeAbelianSheafHomAddEquiv_map_comp
    (homOfLE h) (openFree X U) (CategoryStruct.id _)).symm.trans
      (congrArg (CategoryTheory.Sheaf.freeAbelianSheafHomAddEquiv V (openFree X U))
        (Category.comp_id _)))

local macro "cycleProj" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "homology\u03c0")
local macro "cycleNat" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "homology\u03c0_naturality_assoc")
local macro "cycleHom" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "homology\u03c0_singleObjHomologySelfIso_hom")

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4800 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift the open generator to a cycle in a roof representing the
given derived morphism. A zero degree-zero term kills this lift. -/
theorem locally_zero_arrow (K : AnalyticComplex X) (z : IsZero (K.X 0))
    (f : Quiver.Hom (openSource X U) (DerivedCategory.Q.obj K))
    (hx : Membership.mem U x) :
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) => Membership.mem V x /\
    Exists fun h : V <= U => CategoryStruct.comp (openIn X h) f = 0 := by
  let S := single (AnalyticAdditiveSheaf X) (ComplexShape.up Int) 0
  refine Exists.elim (DerivedCategory.right_fac (X := S.obj (openFree X U)) f)
    fun L hl => Exists.elim hl fun s hs => Exists.elim hs fun iso h =>
    Exists.elim h fun g hg => ?_
  have qi : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp iso
  let a := CategoryStruct.comp (cycleProj L 0) (CategoryStruct.comp (homologyMap s 0)
    (singleObjHomologySelfIso (ComplexShape.up Int) 0 (openFree X U)).hom)
  have sur : Epi a := by unfold a; infer_instance
  have eq : CategoryStruct.comp (L.iCycles 0) (s.f 0) =
      CategoryStruct.comp a (singleObjXSelf (ComplexShape.up Int) 0 (openFree X U)).inv := by
    unfold a
    erw [cycleNat, cycleHom, Category.assoc,
      <- singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc, cyclesMap_i]
  refine Exists.elim (local_section X U x a hx) fun V hv =>
    Exists.elim hv.2 fun h ha => Exists.elim ha fun b hb =>
    Exists.intro V (And.intro hv.1 (Exists.intro h ?_))
  let w : Quiver.Hom (S.obj (openFree X V)) L :=
    mkHomFromSingle (CategoryStruct.comp b (L.iCycles 0))
      (fun j _ => (Category.assoc _ _ _).trans
        ((congrArg (fun k => CategoryStruct.comp b k) (L.iCycles_d 0 j)).trans comp_zero))
  have lift : CategoryStruct.comp w s = S.map ((siteFree X).map (homOfLE h)) := by
    apply from_single_hom_ext
    unfold w S
    rw [comp_f, mkHomFromSingle_f, single_map_f_self, Category.assoc,
      Category.assoc, eq, <- Category.assoc b, hb]
  have die : CategoryStruct.comp w g = 0 := by
    apply from_single_hom_ext
    exact z.eq_of_tgt _ _
  change CategoryStruct.comp (DerivedCategory.Q.map (S.map ((siteFree X).map (homOfLE h)))) f = 0
  rw [hg, <- lift, CategoryTheory.Functor.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc, <- CategoryTheory.Functor.map_comp, die, CategoryTheory.Functor.map_zero]

variable [IsIntegral X.left] [Smooth X.hom] (p : Nat) (hp : 0 < p)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
/-- The zero primitive works on a neighborhood of each point
for the specified reduced input. No Betti vanishing is assumed. -/
theorem zero_primitive_near (e : ReducedInput X p) (hx : Membership.mem U x) :
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) => Membership.mem V x /\
      V <= U /\ isPrimitive X p hp V e 0 := by
  let K := reducedForms X p
  let n : Int := ((2*p : Nat) : Int)
  let T := shiftFunctor (AnalyticComplex X) (-1 : Int)
  let F := shiftFunctor (AnalyticDerived X) n
  let W := (shiftFunctor (AnalyticComplex X) n).obj (T.obj K)
  let i := (DerivedCategory.Q.commShiftIso n).inv.app (T.obj K)
  let j := F.map ((DerivedCategory.Q.commShiftIso (-1 : Int)).inv.app K)
  have zero : IsZero (W.X 0) := by
    change IsZero (K.X (0 + n + -1))
    have high : (p : Int) <= 0 + n + -1 := by unfold n; omega
    have iso := modConstants_iso X p hp (0+n+ -1) (by omega)
    exact (lower_high_zero X p _ high).of_iso (asIso ((modConstants X p).f _)).symm
  let a := analyticOn X p hp U e
  let k := CategoryStruct.comp j i
  refine Exists.elim (locally_zero_arrow X U x W zero (CategoryStruct.comp a k) hx)
    fun V hv => Exists.elim hv.2 fun h hh =>
    Exists.intro V (And.intro hv.1 (And.intro h ?_))
  unfold isPrimitive
  rw [zero_comp, <- analyticOn_natural X p hp h]
  apply (cancel_mono k).mp
  erw [zero_comp, Category.assoc]
  exact hh.symm

end
end LegendreTensor.Hodge
