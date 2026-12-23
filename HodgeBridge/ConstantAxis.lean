/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import GermRank

/-!
# Calibrating the constant sheaf in the actual degree-zero term
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HomologicalComplex TopologicalSpace TopCat.Presheaf

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : Over (Spec (CommRingCat.of Complex)))

abbrev complexRaw : TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
  (CategoryTheory.Functor.const _).obj (AddCommGrpCat.of Complex)

def complexZeroIso :
    Iso ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      AddCommGrpCat).obj (complexRaw X)) ((constantFieldSheafComplexInt Complex X).X 0) :=
  let ev := HomologicalComplex.eval (AnalyticAdditiveSheaf X) (ComplexShape.up Int) 0
  (Iso.trans (ev.mapIso (constantFieldSheafComplexIntIsoSingle Complex X))
    (HomologicalComplex.singleObjXSelf (ComplexShape.up Int) 0 _)).symm

def complexGerms : Quiver.Hom (complexRaw X) ((constantFieldSheafComplexInt Complex X).X 0).obj :=
  CategoryStruct.comp
    (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      (complexRaw X))
    ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).map
      (complexZeroIso X).hom)

theorem complexGerms_iso (x : ComplexPoint X) :
    IsIso ((stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x).map (complexGerms X)) := by
  have h := stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat (complexRaw X)
  unfold complexGerms
  erw [CategoryTheory.Functor.map_comp]
  infer_instance

variable [IsIntegral X.left] [Smooth X.hom] (p : Nat)

def complexSections : Quiver.Hom (complexRaw X) (lowSections X p) :=
  CategoryStruct.comp (complexGerms X)
    (CategoryStruct.comp ((constantsToHolomorphicDeRhamComplexInt X).f 0)
      ((lowerProjection X p).f 0)).hom

variable (x : ComplexPoint X)

def complexAxis : Quiver.Hom (AddCommGrpCat.of Complex) ((lowSections X p).stalk x) :=
  CategoryStruct.comp ((complexRaw X).germ Top.top x (Set.mem_univ x))
    ((stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x).map (complexSections X p))

set_option maxHeartbeats 1800000 in
/-- No complex constants are lost before quotienting by the rational ones. -/
theorem complexAxis_mono (hp : 0 < p) : Mono (complexAxis X p x) := by
  let F := complexRaw X
  have h0 : Mono (F.germ Top.top x (Set.mem_univ x)) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b h
    refine Exists.elim (F.germ_eq x (Set.mem_univ x) (Set.mem_univ x) a b h)
      fun W hw => Exists.elim hw fun _ hi => Exists.elim hi fun i hj =>
      Exists.elim hj fun j e => ?_
    exact e
  have h1 := complexGerms_iso X x
  have h2 := complex_forms_mono X
  have h3 := low_projection_iso X p 0 (by omega)
  let L := (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of (ComplexPoint X))).comp
    (stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x)
  let a := CategoryStruct.comp ((constantsToHolomorphicDeRhamComplexInt X).f 0)
    ((lowerProjection X p).f 0)
  have ha : Mono a := by unfold a; infer_instance
  have h4 := L.map_mono a
  unfold complexAxis complexSections
  erw [CategoryTheory.Functor.map_comp]
  change Mono (CategoryStruct.comp (F.germ Top.top x (Set.mem_univ x))
    (CategoryStruct.comp
      ((stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x).map (complexGerms X))
      (L.map a)))
  rw [AddCommGrpCat.mono_iff_injective]
  have j := (ConcreteCategory.bijective_of_isIso
    ((stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat x).map (complexGerms X))).1
  exact ((AddCommGrpCat.mono_iff_injective _).mp h4).comp
    (j.comp ((AddCommGrpCat.mono_iff_injective _).mp h0))

variable (V : Opens (TopCat.of (ComplexPoint X)))

def complexSample (c : Complex) : lowSample X p V :=
  (complexSections X p).app (Opposite.op V) c

theorem sample_complex (c : Complex) (y : V) :
    sampleGerm X p V (complexSample X p V c) y = complexAxis X p y.val c := by
  have e : (complexRaw X).germ V y.val y.property c =
      (complexRaw X).germ Top.top y.val (Set.mem_univ y.val) c :=
    (complexRaw X).germ_res_apply (homOfLE le_top) y.val y.property c
  let T := (stalkFunctor (X := TopCat.of (ComplexPoint X)) AddCommGrpCat y.val).map
    (complexSections X p)
  have transport := stalkFunctor_map_germ_apply V y.val y.property (complexSections X p) c
  exact transport.symm.trans (congrArg (fun z => T z) e)

end
end LegendreTensor.Hodge
