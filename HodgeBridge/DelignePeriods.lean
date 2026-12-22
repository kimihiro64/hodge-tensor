/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LowerForms
import RationalFiltration

/-!
# A rational analytic lift with form degrees strictly below p

The constant rational sheaf uses the same comparison as the pinned
Hodge statement. No Tate factor is inserted into this comparison.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CochainComplex

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex))) [IsIntegral X.left] [Smooth X.hom]
    (p : Nat)

def compareLow : Quiver.Hom (constantFieldSheafComplexInt Rat X) (lowerForms X p) :=
  CategoryStruct.comp (fieldToHolomorphicDeRhamComplexInt Rat X) (lowerProjection X p)

def rationalDeligne : AnalyticComplex X := mappingCocone (compareLow X p)

def forgetForms : Quiver.Hom (rationalDeligne X p) (constantFieldSheafComplexInt Rat X) :=
  mappingCocone.fst (compareLow X p)

omit [IsIntegral X.left] [Smooth X.hom] in
theorem rational_off_zero (j : Int) (ne : Not (j = 0)) :
    IsZero ((constantFieldSheafComplexInt Rat X).X j) := by
  let E := HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) j
  apply IsZero.of_iso _ (E.mapIso (constantFieldSheafComplexIntIsoSingle Rat X))
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up Int) 0
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of Rat)) j ne

/-- All the degree-zero data comes from the constant rational sheaf. -/
theorem forget_zero_iso : IsIso ((forgetForms X p).f 0) := by
  let g := compareLow X p
  have z : (mappingCocone.snd g).v 0 (-1) rfl = 0 :=
    (lower_negative X p (-1) (by decide)).eq_of_tgt _ _
  have e := mappingCocone.id_X g 0 (-1) rfl
  rw [z, zero_comp, add_zero] at e
  exact IsIso.mk (Exists.intro ((mappingCocone.inl g).v 0 0 (add_zero 0))
    (And.intro e (mappingCocone.inl_v_fst_f g 0)))

/-- Outside degree zero, the object is the previous term of the quotient. -/
def previousTerm (j : Int) (ne : Not (j = 0)) :
    Iso ((rationalDeligne X p).X j) ((lowerForms X p).X (j + -1)) where
  hom := (mappingCocone.snd (compareLow X p)).v j (j + -1) rfl
  inv := (mappingCocone.inr (compareLow X p)).val.v (j + -1) j (by omega)
  hom_inv_id := by
    let g := compareLow X p
    have z : (mappingCocone.fst g).f j = 0 := (rational_off_zero X j ne).eq_of_tgt _ _
    have e := mappingCocone.id_X g j (j + -1) rfl
    rw [z, zero_comp, zero_add] at e
    exact e
  inv_hom_id := mappingCocone.inr_v_snd_v (compareLow X p) _ _ (by omega)

/-- In degrees 1 through p one obtains the actual holomorphic forms. -/
def formTerm (j : Int) (pos : 0 < j) (le : j <= p) :
    Iso ((rationalDeligne X p).X j) ((holomorphicDeRhamComplexInt X).X (j + -1)) := by
  have i := low_projection_iso X p (j + -1) (by omega)
  exact Iso.trans (previousTerm X p j (by omega))
    (asIso ((lowerProjection X p).f (j + -1))).symm

theorem deligne_outside (j : Int) (out : j < 0 \/ (p : Int) < j) :
    IsZero ((rationalDeligne X p).X j) := by
  refine IsZero.of_iso ?_ (previousTerm X p j (by omega))
  rcases out with lo | hi
  next => exact lower_negative X p _ (by omega)
  next => exact lower_high_zero X p _ (by omega)

abbrev DeligneClass := Hypercohomology X (rationalDeligne X p) (2*p : Nat)

def deligneBetti (d : DeligneClass X p) :=
  hypercohomologyAddEquivConstantCohomology Rat X (2*p)
    (hypercohomologyMap X (forgetForms X p) (2*p : Nat) d)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- Every rational Hodge class has an analytic lift, and the first
projection of every lift is a rational Hodge class. -/
theorem deligne_image (v : AmbientClass X (2*p)) :
    (Exists fun d => deligneBetti X p d = v) <->
      Membership.mem (hodgeClasses Rat X p) v := by
  let e := hypercohomologyAddEquivConstantCohomology Rat X (2*p)
  let a := e.symm v
  have compare : fieldToDeRhamCohomologyLinear Rat X (2*p) v =
      hypercohomologyMap X (fieldToHolomorphicDeRhamComplexInt Rat X) (2*p : Nat) a := rfl
  rw [hodge_mem_iff_single, <- lower_kernel_iff, compare,
    <- hypercohomologyMap_comp_apply, hyper_fiber_iff]
  constructor
  next =>
    intro h
    refine Exists.elim h fun d hd => Exists.intro d ?_
    exact (e.eq_symm_apply).mpr hd
  next =>
    intro h
    refine Exists.elim h fun d hd => Exists.intro d ?_
    exact (e.eq_symm_apply).mp hd

end
end LegendreTensor.Hodge
