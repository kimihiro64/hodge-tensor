/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import DeligneFrame

/-!
# Rational constants in the lower complex
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HomologicalComplex

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex)))

local macro "homoPnat" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "homology\u03c0_naturality")
local macro "homoPiso" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex "isIso_homology\u03c0")

local macro "singleZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CochainComplex "single\u2080")

theorem rational_off_zero_complex (j : Int) (ne : Not (j = 0)) :
    IsZero ((constantFieldSheafComplexInt Complex X).X j) := by
  let E := HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) j
  apply IsZero.of_iso _ (E.mapIso (constantFieldSheafComplexIntIsoSingle Complex X))
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up Int) 0
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of Complex)) j ne

set_option maxHeartbeats 700000 in
theorem rat_complex_mono :
    Mono ((fieldToComplexConstantSheafComplexInt Rat X).f 0) := by
  let F := Algebra.linearMap Rat Complex
  have inj : Function.Injective F := (algebraMap Rat Complex).injective
  refine Exists.elim (F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj))
    fun R hR => ?_
  let a := AddCommGrpCat.ofHom (algebraMap Rat Complex).toAddMonoidHom
  let b := AddCommGrpCat.ofHom R.toAddMonoidHom
  have ab : CategoryStruct.comp a b = CategoryStruct.id _ := by
    apply AddCommGrpCat.ext
    intro t
    exact DFunLike.congr_fun hR t
  let T := TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))
  let S := singleZero (AnalyticAdditiveSheaf X)
  let e := ComplexShape.embeddingUpNat
  let r := HomologicalComplex.extendMap (S.map (T.map b)) e
  have eq : CategoryStruct.comp (fieldToComplexConstantSheafComplexInt Rat X) r =
      CategoryStruct.id _ := by
    have c : CategoryStruct.comp (T.map a) (T.map b) = CategoryStruct.id _ := by
      rw [<- T.map_comp, ab, T.map_id]
    have d := (S.map_comp (T.map a) (T.map b)).symm.trans
      ((congrArg (fun z => S.map z) c).trans (S.map_id _))
    exact (HomologicalComplex.extendMap_comp (S.map (T.map a)) (S.map (T.map b)) e).symm.trans
      ((congrArg (fun z => HomologicalComplex.extendMap z e) d).trans
        (HomologicalComplex.extendMap_id _ e))
  have ev := congrArg (fun v => HomologicalComplex.Hom.f v 0) eq
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at ev
  exact mono_of_mono_fac ev

variable [IsIntegral X.left] [Smooth X.hom]

set_option maxHeartbeats 800000 in
theorem complex_forms_mono :
    Mono ((constantsToHolomorphicDeRhamComplexInt X).f 0) := by
  let K := constantComplexSheafComplexInt X
  let f := constantsToHolomorphicDeRhamComplexInt X
  have left : IsZero (K.X (-1)) := rational_off_zero_complex X (-1) (by decide)
  have right : IsZero (K.X 1) := rational_off_zero_complex X 1 (by decide)
  have iso := K.isIso_iCycles 0 1 (by simp) (right.eq_of_tgt _ _)
  have iso' := homoPiso K (-1) 0 (by simp) (left.eq_of_src _ _)
  have hm := (quasiIsoAt_iff_isIso_homologyMap f 0).mp inferInstance
  have cm : Mono (cyclesMap f 0) := mono_of_mono_fac (homoPnat f 0).symm
  have mul : Mono (CategoryStruct.comp (K.iCycles 0) (f.f 0)) := by
    rw [<- cyclesMap_i]
    infer_instance
  change Mono (f.f 0)
  rw [<- IsIso.inv_hom_id_assoc (K.iCycles 0) (f.f 0)]
  infer_instance

theorem compareLow_mono (p : Nat) (pos : 0 < p) : Mono (compareLow X p) := by
  apply HomologicalComplex.mono_of_mono_f
  intro j
  by_cases z : j = 0
  next =>
    subst j
    have a := rat_complex_mono X
    have b := complex_forms_mono X
    have c := low_projection_iso X p 0 (by omega)
    unfold compareLow fieldToHolomorphicDeRhamComplexInt
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    infer_instance
  next => exact (rational_off_zero X j z).mono _

open CategoryTheory.Pretriangulated

local macro "quotConst" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0")

local macro "firstArrow" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated.Triangle "mor\u2081")

variable (p : Nat)

def reducedForms : AnalyticComplex X := cokernel (compareLow X p)

def modConstants : Quiver.Hom (lowerForms X p) (reducedForms X p) :=
  quotConst (compareLow X p)

theorem reduced_exact (pos : 0 < p) :
    (ShortComplex.mk (compareLow X p) (modConstants X p)
      (cokernel.condition (compareLow X p))).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (compareLow_mono X p pos) ?_
  next => exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  next => exact inferInstanceAs (Epi (quotConst (compareLow X p)))

def reducedReading (n : Int) :
    Equiv (Hypercohomology X (reducedForms X p) (n - 1))
      (FromConstant X ((shiftFunctor _ (-1 : Int)).obj
        (DerivedCategory.Q.obj (reducedForms X p))) n) :=
  (derivedReading X (reducedForms X p) (n - 1)).trans
    (Iso.homCongr (Iso.refl _) ((shiftFunctorAdd' (AnalyticDerived X)
      (-1 : Int) n (n - 1) (by omega)).app (DerivedCategory.Q.obj (reducedForms X p))))

def reducedBoundary (pos : 0 < p) (n : Int)
    (d : Hypercohomology X (reducedForms X p) (n - 1)) :
    Hypercohomology X (constantFieldSheafComplexInt Rat X) n :=
  let T := (DerivedCategory.triangleOfSES (reduced_exact X p pos)).invRotate
  (derivedReading X _ n).symm
    (CategoryStruct.comp (reducedReading X p n d) ((shiftFunctor _ n).map (firstArrow T)))

set_option maxHeartbeats 1200000 in
theorem from_reduced (pos : 0 < p) (n : Int)
    (a : Hypercohomology X (constantFieldSheafComplexInt Rat X) n)
    (zero : hypercohomologyMap X (compareLow X p) n a = 0) :
    Exists fun d => reducedBoundary X p pos n d = a := by
  let T := DerivedCategory.triangleOfSES (reduced_exact X p pos)
  have mem := DerivedCategory.triangleOfSES_distinguished (reduced_exact X p pos)
  have killed := (derivedReading_map X (compareLow X p) n a).symm.trans
    ((congrArg (derivedReading X (lowerForms X p) n) zero).trans
      (hypercohomologyEquiv_zero X (lowerForms X p) n))
  refine Exists.elim (shifted_lift X T.invRotate (inv_rot_of_distTriang T mem)
    n (derivedReading X _ n a) killed) fun v hv => ?_
  refine Exists.elim ((reducedReading X p n).surjective v) fun d hd => Exists.intro d ?_
  unfold reducedBoundary
  apply (derivedReading X _ n).injective
  rw [Equiv.apply_symm_apply, hd]
  exact hv

def reducedBetti (pos : 0 < p)
    (d : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int))) :=
  hypercohomologyAddEquivConstantCohomology Rat X (2*p)
    (reducedBoundary X p pos (2*p : Nat) d)

theorem reduce_lift (pos : 0 < p) (d : DeligneClass X p) :
    Exists fun e => reducedBetti X p pos e = deligneBetti X p d := by
  let a := hypercohomologyMap X (forgetForms X p) (2*p : Nat) d
  have kill := (hyper_fiber_iff X (compareLow X p) (2*p : Nat) a).mpr (Exists.intro d rfl)
  refine Exists.elim (from_reduced X p pos (2*p : Nat) a kill) fun e he => Exists.intro e ?_
  exact congrArg (hypercohomologyAddEquivConstantCohomology Rat X (2*p)) he

theorem modConstants_iso (pos : 0 < p) (j : Int) (ne : Not (j = 0)) :
    IsIso ((modConstants X p).f j) := by
  have se := (reduced_exact X p pos).map_of_exact
    (HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) j)
  exact se.isIso_g_iff.mpr (rational_off_zero X j ne)

theorem reduced_one (j : Int) (ne : Not (j = 0)) :
    IsZero ((reducedForms X 1).X j) := by
  have iso := modConstants_iso X 1 (by decide) j ne
  exact (lower_one X j ne).of_iso (asIso ((modConstants X 1).f j)).symm

local macro "zeroTriangleComp" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Pretriangulated
    "comp_distTriang_mor_zero\u2081\u2082")

set_option maxHeartbeats 1200000 in
theorem reduced_killed (pos : 0 < p) (n : Int)
    (e : Hypercohomology X (reducedForms X p) (n - 1)) :
    hypercohomologyMap X (compareLow X p) n (reducedBoundary X p pos n e) = 0 := by
  let T := DerivedCategory.triangleOfSES (reduced_exact X p pos)
  have mem := DerivedCategory.triangleOfSES_distinguished (reduced_exact X p pos)
  have zero : CategoryStruct.comp (firstArrow T.invRotate)
      (DerivedCategory.Q.map (compareLow X p)) = 0 :=
    zeroTriangleComp T.invRotate (inv_rot_of_distTriang T mem)
  apply (derivedReading X (lowerForms X p) n).injective
  rw [derivedReading_map]
  unfold reducedBoundary
  rw [Equiv.apply_symm_apply, Category.assoc]
  let S := shiftFunctor (AnalyticDerived X) n
  have hz :=
    (S.map_comp (firstArrow T.invRotate) (DerivedCategory.Q.map (compareLow X p))).symm.trans
      ((congrArg (fun g => S.map g) zero).trans (S.map_zero _ _))
  exact (congrArg (fun g => CategoryStruct.comp (reducedReading X p n e) g) hz).trans
    (comp_zero.trans (hypercohomologyEquiv_zero X (lowerForms X p) n).symm)

theorem reduced_image (pos : 0 < p) (v : AmbientClass X (2*p)) :
    (Exists fun e => reducedBetti X p pos e = v) <->
      Membership.mem (hodgeClasses Rat X p) v := by
  rw [<- deligne_image]
  constructor
  next =>
    intro h
    refine Exists.elim h fun e he => ?_
    refine Exists.elim ((hyper_fiber_iff X (compareLow X p) (2*p : Nat) _).mp
      (reduced_killed X p pos (2*p : Nat) e)) fun d hd => Exists.intro d ?_
    exact (congrArg (hypercohomologyAddEquivConstantCohomology Rat X (2*p)) hd).trans he
  next =>
    intro h
    refine Exists.elim h fun d hd => Exists.elim (reduce_lift X p pos d)
      fun e he => Exists.intro e (he.trans hd)

set_option maxHeartbeats 1400000 in
theorem hodge_iff_reduced :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (pos : 0 < q) (e : Hypercohomology Y (reducedForms Y q)
          ((2*q : Nat) - (1 : Int))) (x : PeriodDomain Y q),
        rationalPeriod Y q (reducedBetti Y q pos e) x = 1 -> patchSaving Y q x := by
  constructor
  next =>
    intro h Y _ _ _ q pos e x unit
    have alg := h Y q ((reduced_image Y q pos _).mp (Exists.intro e rfl))
    apply (patchSaving_iff Y q x).mpr
    intro lift
    exact one_ne_zero (unit.symm.trans
      ((algebraic_iff_lift_tests Y q _).mp alg x lift))
  next =>
    intro test
    apply hodge_iff_no_frame.mpr
    intro Y _ _ _ q pos r frame
    refine Exists.elim frame fun d hd => Exists.elim hd fun x hx => ?_
    by_contra ne
    let i : Fin r := Fin.mk 0 (Nat.pos_of_ne_zero ne)
    refine Exists.elim (reduce_lift Y q pos (d i)) fun e he => ?_
    apply (hx.2 i).2.2.1
    apply test Y q pos e (x i)
    rw [he, hx.1, ite_eq_left rfl]

end
end LegendreTensor.Hodge
