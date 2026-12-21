/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 LegendreTensor contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.CohomologyFlasqueModel
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.CohomologyInjectiveModel
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SingularSectionNaturality
import SupportRestriction

/-!
# Changing support in the sheaf and singular comparisons

The construction extends the fixed-support restriction argument of
the Formal Conjectures Authors in SectionRestrictionConeNaturality
and SingularSectionNaturality, at HodgeConjecture revision
2ead713179628a3c738197d5996f51c8a9c886ac. Both open sets in the
comparison may change. The last step identifies the resulting
absolute class on every patch.
-/

set_option autoImplicit false
open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory.Limits AlgebraicTopology.Singular TopCat.Sheaf
open CategoryTheory.Abelian
namespace LegendreTensor.Hodge
noncomputable section
local infixr:80 " >>c " => CategoryStruct.comp

section Sections

variable (Y : TopCat.{0}) {U D V W : Opens Y} (h : D <= U) (t : W <= V)
  (K : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) Int)

set_option maxHeartbeats 1000000 in
/-- Restriction on the two ambient opens together with enlargement of
the allowed support gives a morphism of short complexes. -/
def supportRectangle :
    Quiver.Hom (supportRestrictionSectionsComplexShortComplex Y U V K)
      (supportRestrictionSectionsComplexShortComplex Y D W K) := by
  let e := supportRestrictionSectionsIntersectionIso Y U V K
  let f := supportRestrictionSectionsIntersectionIso Y D W K
  let b := sectionComplexRestriction Y (ComplexShape.up Int) K (homOfLE (inf_le_inf t h))
  let a := sectionComplexRestriction Y (ComplexShape.up Int) K (homOfLE t)
  refine ShortComplex.Hom.mk (supportedSectionsRestriction Y h t K) a
    (e.hom >>c b >>c f.inv) ?_ ?_
  next =>
    let r := ((sheafSectionsSupportedOutsideMap Y h).mapHomologicalComplex
      (ComplexShape.up Int)).app K
    have hr : r >>c (supportRestrictionComplexShortComplex Y D K).f =
        (supportRestrictionComplexShortComplex Y U K).f := by
      apply HomologicalComplex.Hom.ext
      funext n
      exact NatTrans.congr_app (sheafSectionsSupportedOutsideMap_inclusion Y h) (K.X n)
    let F := (supportEvaluation Y V).mapHomologicalComplex (ComplexShape.up Int)
    let G := (supportEvaluation Y W).mapHomologicalComplex (ComplexShape.up Int)
    let q := (supportEvaluationRestriction Y (homOfLE t)).mapHomologicalComplex
      (ComplexShape.up Int)
    change (F.map r >>c q.app _) >>c G.map (supportRestrictionComplexShortComplex Y D K).f =
      F.map (supportRestrictionComplexShortComplex Y U K).f >>c q.app _
    erw [Category.assoc, <- q.naturality (supportRestrictionComplexShortComplex Y D K).f,
      <- Category.assoc, <- F.map_comp, hr]
    rfl
  next =>
    apply (cancel_mono f.hom).mp
    dsimp only [b, e, f]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [Category.assoc a, supportRestrictionSectionsIntersectionIso_restriction Y D W K,
      <- Category.assoc, supportRestrictionSectionsIntersectionIso_restriction Y U V K]
    exact (sectionComplexRestriction_square Y (ComplexShape.up Int) K
      (Opens.infLELeft V U) (Opens.infLELeft W D)
      (homOfLE t) (homOfLE (inf_le_inf t h))).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
/-- The homology identification with a restriction cone commutes with
the simultaneous change of the excluded and ambient opens. -/
theorem supportRectangle_homology
    (hK : forall n, (K.X n).IsFlasque) (n : Int) :
    HomologicalComplex.homologyMap (supportedSectionsRestriction Y h t K) n >>c
      (supportedSectionHomologyIsoRestrictionCone Y D W K hK n).hom =
    (supportedSectionHomologyIsoRestrictionCone Y U V K hK n).hom >>c
      HomologicalComplex.homologyMap
        (sectionComplexRestrictionConeMap Y K (Opens.infLELeft V U) (Opens.infLELeft W D)
          (homOfLE t) (homOfLE (inf_le_inf t h))) (n - 1) := by
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up Int) (n - 1)
  let src := supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque Y U V K hK
  let dst := supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque Y D W K hK
  have nat := CochainComplex.mappingCocone.shortExactHomologyIsoCone_naturality_assoc
    (supportRectangle Y h t K) src dst (n - 1) n (by omega)
    (H.map (supportRestrictionSectionsConeIso Y D W K).hom)
  refine nat.trans ?_
  let k := (CochainComplex.mappingCocone.shortExactHomologyIsoCone
    (supportRestrictionSectionsComplexShortComplex Y U V K) src (n - 1) n (by omega)).hom
  let q := H.map (supportRestrictionSectionsConeIso Y U V K).hom
  let j := H.map (sectionComplexRestrictionConeMap Y K (Opens.infLELeft V U)
    (Opens.infLELeft W D) (homOfLE t) (homOfLE (inf_le_inf t h)))
  refine Eq.trans ?_ (Category.assoc k q j).symm
  refine congrArg (CategoryStruct.comp k) ?_
  unfold q j
  change H.map _ >>c H.map _ = H.map _ >>c H.map _
  erw [<- H.map_comp, <- H.map_comp, supportRestrictionSectionsConeIso_hom,
    supportRestrictionSectionsConeIso_hom]
  dsimp only [sectionComplexRestrictionConeMap]
  rw [<- CochainComplex.mappingCone.map_comp, <- CochainComplex.mappingCone.map_comp]
  dsimp only [supportRectangle]
  simp only [Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

end Sections

section Singular

variable (Y : TopCat.{0}) [T2Space Y] [forall V : Opens Y, ParacompactSpace V]
  {U D V W : Opens Y} (h : D <= U) (t : W <= V)

set_option maxHeartbeats 1600000 in
/-- Naturality on the open restriction cones of singular sheaves. -/
theorem singularRectangle_cone (n : Int) :
    HomologicalComplex.homologyMap
      (supportedSectionsRestriction Y h t (rationalSingularCochainComplex Y)) n >>c
      (supportedSingularSectionConeHomologyIso Y D W n).hom =
    (supportedSingularSectionConeHomologyIso Y U V n).hom >>c
      HomologicalComplex.homologyMap
        (openSingularSheafRestrictionConeMap Rat Y (Opens.infLELeft V U) (Opens.infLELeft W D)
          (homOfLE t) (homOfLE (inf_le_inf t h))) (n - 1) := by
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up Int) (n - 1)
  let K := rationalSingularCochainComplex Y
  have e := supportRectangle_homology Y h t K (fun _ => inferInstance) n
  have r := congrArg H.map (sectionComplexRestrictionExtendConeIso_naturality Y
    (singularCochainSheafComplex Rat Y) (Opens.infLELeft V U) (Opens.infLELeft W D)
    (homOfLE t) (homOfLE (inf_le_inf t h)))
  rw [H.map_comp, H.map_comp] at r
  dsimp only [supportedSingularSectionConeHomologyIso, Iso.trans_hom]
  erw [<- Category.assoc, e, Category.assoc, Category.assoc]
  exact congrArg (CategoryStruct.comp
    (supportedSectionHomologyIsoRestrictionCone Y U V K (fun _ => inferInstance) n).hom) r

set_option maxHeartbeats 1600000 in
/-- The comparison to relative singular cohomology respects both maps
in the square of opens. -/
theorem singularRectangle_relative (n : Nat)
    (z : ((((supportEvaluation Y V).mapHomologicalComplex (ComplexShape.up Int)).obj
      (supportedRationalSingularCochainComplex Y U))).homology (n : Int)) :
    supportedRationalSingularSectionCohomologyEquivRelative Y D W n
      (HomologicalComplex.homologyMap
        (supportedSectionsRestriction Y h t (rationalSingularCochainComplex Y)) (n : Int) z) =
    relativeCohomologyMap Rat n
      (openInclusionPairMap Y (Opens.infLELeft V U) (Opens.infLELeft W D)
        (homOfLE t) (homOfLE (inf_le_inf t h)))
      (supportedRationalSingularSectionCohomologyEquivRelative Y U V n z) := by
  have e := congrArg (fun f => f z) (singularRectangle_cone Y h t (n : Int))
  refine (congrArg (openSingularSheafRestrictionConeCohomologyEquivRelative Y
    (Opens.infLELeft W D) n) e).trans ?_
  exact openSingularSheafRestrictionConeCohomologyEquivRelative_naturality Y
    (Opens.infLELeft V U) (Opens.infLELeft W D) (homOfLE t)
    (homOfLE (inf_le_inf t h)) n ((supportedSingularSectionConeHomologyIso Y U V n).hom z)

end Singular

section Resolution

variable (Y : TopCat.{0}) [T2Space Y] [forall V : Opens Y, ParacompactSpace V]
    (hY : forall (x : Y) (V : Opens Y), Membership.mem V x ->
      Exists fun W : Opens Y => And (Membership.mem W x) (And (ContractibleSpace W) (W <= V)))

set_option maxHeartbeats 1500000 in
/-- Under the inverse comparison, simultaneous restriction and support
enlargement on the injective side gives the same map on singular sections. -/
theorem inverseComparison_rectangle {U D V W : Opens Y} (h : D <= U) (t : W <= V)
    (n : Int)
    (z : ((((supportEvaluation Y V).mapHomologicalComplex (ComplexShape.up Int)).obj
      (((sheafSectionsSupportedOutside Y U).mapHomologicalComplex (ComplexShape.up Int)).obj
        (rationalConstantInjectiveComplex Y)))).homology n) :
    (supportedSingularInjectiveHomologyIso Y hY D W n).addCommGroupIsoToAddEquiv.symm
      (HomologicalComplex.homologyMap
        (supportedSectionsRestriction Y h t (rationalConstantInjectiveComplex Y)) n z) =
    HomologicalComplex.homologyMap
      (supportedSectionsRestriction Y h t (rationalSingularCochainComplex Y)) n
      ((supportedSingularInjectiveHomologyIso Y hY U V n).addCommGroupIsoToAddEquiv.symm z) := by
  let e := (supportedSingularInjectiveHomologyIso Y hY U V n).addCommGroupIsoToAddEquiv
  let f := (supportedSingularInjectiveHomologyIso Y hY D W n).addCommGroupIsoToAddEquiv
  have hc := supportedSectionsRestriction_naturality Y h t
    (singularToConstantInjectiveComplex Y hY)
  have hh := congrArg (fun g => HomologicalComplex.homologyMap g n) hc
  simp only [HomologicalComplex.homologyMap_comp] at hh
  apply f.injective
  rw [AddEquiv.apply_symm_apply]
  have hu := congrArg (fun g => g (e.symm z)) hh
  exact (congrArg (fun x => HomologicalComplex.homologyMap
    (supportedSectionsRestriction Y h t (rationalConstantInjectiveComplex Y)) n x)
      (e.apply_symm_apply z).symm).trans hu.symm

end Resolution

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A map of support pairs associated with an enlargement of closed supports. -/
def enlargePair {A B : Closeds (ComplexPoint X)} (h : B.compl <= A.compl) :
    Quiver.Hom (supportPair X B) (supportPair X A) :=
  openInclusionPairMap (TopCat.of (ComplexPoint X))
    (Opens.infLELeft Top.top A.compl) (Opens.infLELeft Top.top B.compl)
    (homOfLE (le_refl Top.top)) (homOfLE (inf_le_inf (le_refl Top.top) h))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
/-- The relative cohomology comparison commutes with enlargement of
closed supports. The two maps are those of the actual pairs. -/
theorem supportedSingularEquiv_enlarge {A B : Closeds (ComplexPoint X)}
    (h : B.compl <= A.compl) (n : Nat) (a : SupportedClass X A n) :
    let Y := TopCat.of (ComplexPoint X)
    let F := (TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of Rat)
    let V : Opens Y := Top.top
    let i := homOfLE (le_top : A.compl <= V)
    let j := homOfLE (le_top : B.compl <= V)
    supportedSingularEquiv X B n (CategoryTheory.Sheaf.relH.restrict F i j
      (homOfLE h) (CategoryStruct.id V) (Subsingleton.elim _ _) n a) =
    relativeCohomologyMap Rat n (enlargePair X h) (supportedSingularEquiv X A n a) := by
  intro Y F V i j
  let _ : forall T : Opens (ComplexPoint X), ParacompactSpace T := openParacompactSpace X
  let z := rationalSupportAddEquivSupportedInjectiveHomology X A n a
  have inj := @relHAddEquivSupportedSectionsHomology_restrict Y A.compl V A.compl
    B.compl V B.compl (top_inf_eq _) (top_inf_eq _) h (le_refl V) h inferInstance
    F (ambientRationalInjectiveComplex X) (ambientRationalInjectiveComplex_isKInjective X)
    (ambientRationalInjectiveSingleAugmentation X)
    (ambientRationalInjectiveSingleAugmentation_quasiIso X) n a
  let e := (supportedSingularInjectiveHomologyIso Y (exists_contractibleOpen_le X)
    B.compl V n).addCommGroupIsoToAddEquiv.symm
  let v := supportedRationalSingularSectionCohomologyEquivRelative Y B.compl V n
  have hs := inverseComparison_rectangle Y (exists_contractibleOpen_le X) h (le_refl V)
    (n : Int) z
  have hi := (congrArg e inj).trans hs
  have hg := congrArg v hi
  refine hg.trans ?_
  exact singularRectangle_relative Y h (le_refl V) n
    ((supportedSingularInjectiveHomologyIso Y (exists_contractibleOpen_le X)
      A.compl V n).addCommGroupIsoToAddEquiv.symm z)

set_option maxHeartbeats 1600000 in
/-- Forgetting a support in the upstream sheaf model gives precisely
the absolute class of the corresponding relative singular class. -/
theorem ambientOnPatch_forget (Z : Closeds (ComplexPoint X)) (n : Nat)
    (a : SupportedClass X Z n) (U : Opens (ComplexPoint X)) :
    let Y := TopCat.of (ComplexPoint X)
    let j := (Opens.toTopCat Y).map (homOfLE (le_top : U <= Top.top))
    ambientOnPatch X U n (AlgebraicGeometry.ComplexPoint.forgetSupport Rat X Z n a) =
      cohomologyMap Rat n j
        (relativeCohomologyToAbsolute Rat (supportPair X Z) n
          (supportedSingularEquiv X Z n a)) := by
  intro Y j
  have h : (Top.top : Closeds Y).compl <= Z.compl := by
    have he : (Top.top : Closeds Y).compl = Bot.bot := by ext; simp
    rw [he]
    exact bot_le
  let f := enlargePair X (A := Z) (B := Top.top) h
  let b := supportedSingularEquiv X Z n a
  have hf : TopPair.Hom.fst f = CategoryStruct.id (supportPair X Z).fst := by
    change (Opens.toTopCat Y).map (CategoryStruct.id Top.top) = _
    exact (Opens.toTopCat Y).map_id _
  have e := relativeToAbsolute_natural f n b
  erw [hf, cohomologyMap_id] at e
  unfold ambientOnPatch
  rw [fullSupport_lift X Z n a h]
  apply congrArg (cohomologyMap Rat n j)
  exact (congrArg (relativeCohomologyToAbsolute Rat (supportPair X Top.top) n)
    (supportedSingularEquiv_enlarge X (A := Z) (B := Top.top) h n a)).trans e.symm

end
end LegendreTensor.Hodge
