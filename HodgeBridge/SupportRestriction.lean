/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.CohomologyFlasqueModel
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.CohomologyInjectiveModel
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SingularSectionNaturality
import SupportPairing

/-!
# Restricting supported sheaf classes to the complement

The relative map factors through a zero morphism of pair sheaves.
We transport that vanishing through both resolutions to calculate
the restriction of the ambient singular class of a cycle.
-/

set_option autoImplicit false
open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory.Limits AlgebraicTopology.Singular TopCat.Sheaf
open CategoryTheory.Abelian
namespace LegendreTensor.Hodge
noncomputable section
-- ASCII spellings of the projections and the degree-zero Ext map.
local macro "cokerProjectionNat" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.coker "\u03c0")
local macro "cokerProjection" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0")
local macro "extFromMap" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080")
local macro "extFromMapAssoc" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_comp_mk\u2080_assoc")

/-- The relative projection is natural for maps of topological pairs. -/
theorem relativeProjection_natural {Y Z : TopPair.{0}} (i : Quiver.Hom Y Z) (n : Nat)
    (c : Homology Rat Y.fst n) :
    relativeHomologyMap Rat n i ((relativeHomologyProjection Rat Y n).hom c) =
      (relativeHomologyProjection Rat Z n).hom (homologyMap Rat n (TopPair.Hom.fst i) c) := by
  have h := (cokerProjectionNat (ChainCategory Rat)).naturality ((chainPairFunctor Rat).map i)
  have hh := congrArg (fun f => HomologicalComplex.homologyMap f n) h.symm
  simp only [HomologicalComplex.homologyMap_comp] at hh
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) c

/-- Restricting the absolute class underlying a relative one is the
same as forgetting after pullback of the relative class. -/
theorem relativeToAbsolute_natural {Y Z : TopPair.{0}} (i : Quiver.Hom Y Z) (n : Nat)
    (a : RelativeCohomology Rat Z n) :
    cohomologyMap Rat n (TopPair.Hom.fst i) (relativeCohomologyToAbsolute Rat Z n a) =
      relativeCohomologyToAbsolute Rat Y n (relativeCohomologyMap Rat n i a) := by
  apply (cohomologyEquivDualHomology Rat Y.fst n).injective
  apply LinearMap.ext
  intro c
  rw [cohomologyEquivDualHomology_cohomologyMap,
    cohomologyEquivDualHomology_relativeCohomologyToAbsolute,
    cohomologyEquivDualHomology_relativeCohomologyToAbsolute,
    relativeCohomologyEquivDualHomology_relativeCohomologyMap,
    relativeProjection_natural]

section Relative

variable {T : Type} [Category.{0} T] {J : GrothendieckTopology T}
    [HasSheafify J AddCommGrpCat.{0}]
    [HasExt.{0} (CategoryTheory.Sheaf J AddCommGrpCat.{0})]
    (F : CategoryTheory.Sheaf J AddCommGrpCat.{0})

/-- Enlarging the support at fixed ambient object leaves the underlying class unchanged. -/
theorem forget_restrict_same {A B V : T} (i : Quiver.Hom A V) (j : Quiver.Hom B V)
    (k : Quiver.Hom B A) (w : CategoryStruct.comp j (CategoryStruct.id V) =
      CategoryStruct.comp k i) (n : Nat) (a : CategoryTheory.Sheaf.relH F n i) :
    CategoryTheory.Sheaf.relH.forget F j n
      (CategoryTheory.Sheaf.relH.restrict F i j k (CategoryStruct.id V) w n a) =
    CategoryTheory.Sheaf.relH.forget F i n a := by
  change (extFromMap _).comp ((extFromMap _).comp a (zero_add n)) (zero_add n) =
    (extFromMap _).comp a (zero_add n)
  rw [extFromMapAssoc]
  simp [CategoryTheory.Sheaf.pairSheafMap]

/-- Pulling a relative class back over an object mapping into its
excluded part gives zero, even if the new excluded part is smaller. -/
theorem restrict_relative_zero {A B V W : T} (i : Quiver.Hom A V) (j : Quiver.Hom B W)
    (k : Quiver.Hom B A) (l : Quiver.Hom W V) (d : Quiver.Hom W A)
    (w : CategoryStruct.comp j l = CategoryStruct.comp k i) (hl : CategoryStruct.comp d i = l)
    (n : Nat) (a : CategoryTheory.Sheaf.relH F n i) :
    CategoryTheory.Sheaf.relH.restrict F i j k l w n a = 0 := by
  have hz : CategoryTheory.Sheaf.pairSheafMap (J := J) i j k l w = 0 := by
    apply (cancel_epi (cokerProjection ((CategoryTheory.Sheaf.freeAbelianSheaf J).map j))).mp
    subst l
    simp [CategoryTheory.Sheaf.pairSheafMap]
  change (extFromMap (CategoryTheory.Sheaf.pairSheafMap i j k l w)).comp a (zero_add n) = 0
  rw [hz]
  simp

end Relative

section OpenPairs

variable (Y : TopCat.{0})
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)]
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)

set_option maxHeartbeats 650000 in
/-- A supported class sent to the pair with empty excluded part still
restricts to zero on any open disjoint from its support. -/
theorem restrict_enlarged_zero {U E V W : Opens Y}
    (hU : U <= V) (hE : E <= U) (hW : W <= U) (n : Nat)
    (a : CategoryTheory.Sheaf.relH F n (homOfLE hU)) :
    let i := homOfLE hU
    let j := homOfLE (le_trans hE hU)
    let k := Opens.infLELeft W E
    let b := CategoryTheory.Sheaf.relH.restrict F i j (homOfLE hE)
      (CategoryStruct.id V) (Subsingleton.elim _ _) n a
    CategoryTheory.Sheaf.relH.restrict F j k (homOfLE inf_le_right)
      (homOfLE (le_trans hW hU)) (Subsingleton.elim _ _) n b = 0 := by
  intro i j k b
  let r := homOfLE (inf_le_right : Min.min W E <= E)
  let t := homOfLE (le_trans hW hU)
  let e := homOfLE hE
  let v := CategoryStruct.id V
  have q := CategoryTheory.Sheaf.pairSheafMap_comp (J := Opens.grothendieckTopology Y)
    i j k e v r t (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  change (extFromMap _).comp ((extFromMap _).comp a (zero_add n)) (zero_add n) = 0
  rw [extFromMapAssoc, <- q]
  exact restrict_relative_zero F i k (CategoryStruct.comp r e) (CategoryStruct.comp t v)
    (homOfLE hW) (Subsingleton.elim _ _) (Subsingleton.elim _ _) n a

set_option maxHeartbeats 1000000 in
/-- The injective model of the full-support class restricts to zero
on a disjoint open. The hypothesis is the actual relative lift. -/
theorem injective_restriction_zero {U E V W : Opens Y}
    (hU : U <= V) (hE : E <= U) (hW : W <= U) (heq : Min.min V E = E)
    (I : CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat) Int)
    [I.IsKInjective] (aug : Quiver.Hom ((CochainComplex.singleFunctor _ 0).obj F) I)
    [QuasiIso aug] (n : Nat) (a : CategoryTheory.Sheaf.relH F n (homOfLE hU)) :
    let b := CategoryTheory.Sheaf.relH.restrict F (homOfLE hU) (homOfLE (le_trans hE hU))
      (homOfLE hE) (CategoryStruct.id V) (Subsingleton.elim _ _) n a
    HomologicalComplex.homologyMap
      (sectionComplexRestriction Y (ComplexShape.up Int)
        (((sheafSectionsSupportedOutside Y E).mapHomologicalComplex (ComplexShape.up Int)).obj I)
        (homOfLE (le_trans hW hU))) n
      (relHAddEquivSupportedSectionsHomology Y E V E heq F I aug n b) = 0 := by
  intro b
  have q := relHAddEquivSupportedSectionsHomology_restrict Y heq
    (rfl : Min.min W E = Min.min W E) (le_refl E) (le_trans hW hU)
    inf_le_right F I aug n b
  erw [supportedSectionsRestriction_refl Y (U := E) (le_trans hW hU) I] at q
  refine q.symm.trans ?_
  have hz := restrict_enlarged_zero Y F hU hE hW n a
  exact (congrArg (relHAddEquivSupportedSectionsHomology Y E W _ rfl F I aug n)
    hz).trans (map_zero _)

end OpenPairs

section Comparison

variable (Y : TopCat.{0}) [T2Space Y] [forall V : Opens Y, ParacompactSpace V]
    (hY : forall (x : Y) (V : Opens Y), Membership.mem V x ->
      Exists fun W : Opens Y => And (Membership.mem W x) (And (ContractibleSpace W) (W <= V)))

set_option maxHeartbeats 1200000 in
/-- Vanishing in the injective resolution implies vanishing of the
corresponding class of supported singular sections on the same open. -/
theorem singularSection_restriction_zero (E V W : Opens Y) (h : W <= V) (n : Int)
    (z : ((((supportEvaluation Y V).mapHomologicalComplex (ComplexShape.up Int)).obj
      (supportedRationalSingularCochainComplex Y E))).homology n)
    (hz : HomologicalComplex.homologyMap
      (sectionComplexRestriction Y (ComplexShape.up Int)
        (((sheafSectionsSupportedOutside Y E).mapHomologicalComplex (ComplexShape.up Int)).obj
          (rationalConstantInjectiveComplex Y)) (homOfLE h)) n
      ((supportedSingularInjectiveHomologyIso Y hY E V n).hom z) = 0) :
    HomologicalComplex.homologyMap
      (sectionComplexRestriction Y (ComplexShape.up Int)
        (supportedRationalSingularCochainComplex Y E) (homOfLE h)) n z = 0 := by
  have hc := supportedSectionsRestriction_naturality Y (le_refl E) h
    (singularToConstantInjectiveComplex Y hY)
  erw [supportedSectionsRestriction_refl Y (U := E) h (rationalSingularCochainComplex Y),
    supportedSectionsRestriction_refl Y (U := E) h (rationalConstantInjectiveComplex Y)] at hc
  have hh := congrArg (fun g => HomologicalComplex.homologyMap g n) hc
  simp only [HomologicalComplex.homologyMap_comp] at hh
  apply (supportedSingularInjectiveHomologyIso Y hY E W n).addCommGroupIsoToAddEquiv.injective
  rw [map_zero]
  exact (congrArg (fun g => g z) hh).trans hz

set_option maxHeartbeats 1000000 in
/-- Passing from sections to relative singular cochains and then to
ordinary cohomology preserves vanishing on the open. -/
theorem singularPatch_restriction_zero (E V W : Opens Y) (h : W <= V) (n : Nat)
    (z : ((((supportEvaluation Y V).mapHomologicalComplex (ComplexShape.up Int)).obj
      (supportedRationalSingularCochainComplex Y E))).homology (n : Int))
    (hz : HomologicalComplex.homologyMap
      (sectionComplexRestriction Y (ComplexShape.up Int)
        (supportedRationalSingularCochainComplex Y E) (homOfLE h)) (n : Int) z = 0) :
    cohomologyMap Rat n ((Opens.toTopCat Y).map (homOfLE h))
      (relativeCohomologyToAbsolute Rat (openInclusionPair Y (Opens.infLELeft V E)) n
        (supportedRationalSingularSectionCohomologyEquivRelative Y E V n z)) = 0 := by
  let f := openInclusionPairMap Y (Opens.infLELeft V E) (Opens.infLELeft W E)
    (homOfLE h) (homOfLE (inf_le_inf_right E h))
  refine (relativeToAbsolute_natural f n _).trans ?_
  have he := supportedRationalSingularSectionCohomologyEquivRelative_naturality Y E
    (homOfLE h) n z
  rw [hz, map_zero] at he
  exact (congrArg (relativeCohomologyToAbsolute Rat
    (openInclusionPair Y (Opens.infLELeft W E)) n) he.symm).trans (map_zero _)

end Comparison

variable (X : CycleBase)

set_option maxHeartbeats 1400000 in
/-- On the top open, enlargement to full support is the unique lift
of the ambient class through the full-support equivalence. -/
theorem fullSupport_lift (Z : Closeds (ComplexPoint X)) (n : Nat)
    (a : SupportedClass X Z n)
    (hE : (Top.top : Closeds (ComplexPoint X)).compl <= Z.compl) :
    let Y := TopCat.of (ComplexPoint X)
    let F := (TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of Rat)
    let V : Opens Y := Top.top
    let i := homOfLE (le_top : Z.compl <= V)
    let j := homOfLE (le_trans hE (le_top : Z.compl <= V))
    (fullSupportEquiv X n).symm
      (AlgebraicGeometry.ComplexPoint.forgetSupport Rat X Z n a) =
      CategoryTheory.Sheaf.relH.restrict F i j (homOfLE hE)
        (CategoryStruct.id V) (Subsingleton.elim _ _) n a := by
  intro Y F V i j
  apply (fullSupportEquiv X n).injective
  rw [AddEquiv.apply_symm_apply, fullSupportEquiv_apply]
  exact congrArg (CategoryTheory.Sheaf.H'.addEquivTerminal isTerminalTop F n)
    (forget_restrict_same F i j (homOfLE hE) (Subsingleton.elim _ _) n a).symm

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 2200000 in
/-- The absolute sheaf class obtained by forgetting support restricts
to zero in singular cohomology on every patch missing that support. -/
theorem ambientOnPatch_forget_zero (Z : Closeds (ComplexPoint X)) (n : Nat)
    (a : SupportedClass X Z n) (W : Opens (ComplexPoint X)) (hW : W <= Z.compl) :
    ambientOnPatch X W n
      (AlgebraicGeometry.ComplexPoint.forgetSupport Rat X Z n a) = 0 := by
  let Y := TopCat.of (ComplexPoint X)
  let _ : forall V : Opens (ComplexPoint X), ParacompactSpace V := openParacompactSpace X
  let F := (TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of Rat)
  let E : Opens Y := (Top.top : Closeds Y).compl
  let V : Opens Y := Top.top
  have hE : E <= Z.compl := by
    have he : E = Bot.bot := by ext; simp [E]
    rw [he]
    exact bot_le
  let h := (le_top : W <= V)
  let b := (fullSupportEquiv X n).symm
    (AlgebraicGeometry.ComplexPoint.forgetSupport Rat X Z n a)
  let u := rationalSupportAddEquivSupportedInjectiveHomology X Top.top n b
  let e := (supportedSingularInjectiveHomologyIso Y
    (exists_contractibleOpen_le X) E V n).addCommGroupIsoToAddEquiv
  refine singularPatch_restriction_zero Y E V W h n (e.symm u) ?_
  refine singularSection_restriction_zero Y (exists_contractibleOpen_le X)
    E V W h n (e.symm u) ?_
  have he : (supportedSingularInjectiveHomologyIso Y
      (exists_contractibleOpen_le X) E V n).hom (e.symm u) = u := e.apply_symm_apply u
  rw [he]
  unfold u b
  rw [fullSupport_lift X Z n a hE]
  exact @injective_restriction_zero Y inferInstance F Z.compl E V W le_top hE hW
    (top_inf_eq _) (ambientRationalInjectiveComplex X)
    (ambientRationalInjectiveComplex_isKInjective X)
    (ambientRationalInjectiveSingleAugmentation X)
    (ambientRationalInjectiveSingleAugmentation_quasiIso X) n a

set_option maxHeartbeats 1400000 in
/-- The normalized upstream cycle class is invisible on every patch
in the complement of its algebraic component. -/
theorem cycleComponent_on_complement (x : X.left) {p : Nat} (hx : Order.coheight x = p)
    (W : Opens (ComplexPoint X)) (hW : W <= (cycleComponentAnalyticClosedSupport X x).compl) :
    ambientOnPatch X W (2*p) (cycleComponentSheafClass X x hx) = 0 :=
  ambientOnPatch_forget_zero X _ _ (cycleComponentSupportedInjectiveClass X x hx) W hW

set_option maxHeartbeats 1500000 in
/-- Restriction from the upstream rational sheaf cohomology group is linear. -/
def patchLinear (U : Opens (ComplexPoint X)) (n : Nat) :
    LinearMap (RingHom.id Rat) (AmbientClass X n) (Cohomology Rat (TopCat.of U) n) :=
  let Y := TopCat.of (ComplexPoint X)
  let j := (Opens.toTopCat Y).map (homOfLE (le_top : U <= Top.top))
  let f := (fullSupportEquiv X n).symm.trans (supportedSingularEquiv X Top.top n)
  AddMonoidHom.toRatLinearMap ((cohomologyMap Rat n j).toAddMonoidHom.comp
    ((relativeCohomologyToAbsolute Rat (supportPair X Top.top) n).toAddMonoidHom.comp
      f.toAddMonoidHom))

set_option maxRecDepth 2048 in
/-- Evaluation of the linear map agrees with the original comparison. -/
theorem patchLinear_apply (U : Opens (ComplexPoint X)) (n : Nat) (a : AmbientClass X n) :
    patchLinear X U n a = ambientOnPatch X U n a := by
  rfl

set_option maxHeartbeats 1400000 in
/-- The restriction of an ambient class vanishing on the complement
of a closed set lifts to relative cohomology on every patch. -/
theorem patch_lift_of_zero (U : Opens (ComplexPoint X)) (Z : Closeds (ComplexPoint X))
    (n : Nat) (a : AmbientClass X n) (ha : ambientOnPatch X Z.compl n a = 0) :
    let S : Set (TopCat.of U) := fun y => Membership.mem (Z : Set (ComplexPoint X)) y.val
    Membership.mem (LinearMap.range
      (AlgebraicTopology.Singular.forgetSupport Rat (TopCat.of U) S n))
      (ambientOnPatch X U n a) := by
  intro S
  rw [singular_lift_iff_restrict_zero]
  let Y := TopCat.of (ComplexPoint X)
  let P := TopPair.ofSubset (X := TopCat.of U) (Compl.compl S)
  let i := (Opens.toTopCat Y).map (homOfLE (le_top : U <= Top.top))
  let j := (Opens.toTopCat Y).map (homOfLE (le_top : Z.compl <= Top.top))
  let k : Quiver.Hom P.snd (TopCat.of Z.compl) :=
    TopCat.ofHom (ContinuousMap.mk
      (fun y => Subtype.mk y.val.val y.property)
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have hw : CategoryStruct.comp P.hom i = CategoryStruct.comp k j := by rfl
  let b := relativeCohomologyToAbsolute Rat (supportPair X Top.top) n
    (supportedSingularEquiv X Top.top n ((fullSupportEquiv X n).symm a))
  have h := congrArg (fun f => cohomologyMap Rat n f) hw
  have h' := (cohomologyMap_comp Rat n P.hom i).symm.trans
    (h.trans (cohomologyMap_comp Rat n k j))
  exact (DFunLike.congr_fun h' b).trans ((congrArg (cohomologyMap Rat n k) ha).trans (map_zero _))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- A positive codimension component has proper Zariski closure. -/
theorem component_proper (x : X.left) {p : Nat} (hp : 0 < p) (hx : Order.coheight x = p) :
    Not (Closeds.mk (closure ({x} : Set X.left)) isClosed_closure = Top.top) := by
  intro h
  have hm : IsMax x := by
    intro y _
    apply Scheme.le_iff_specializes.mpr
    apply specializes_iff_mem_closure.mpr
    change Membership.mem
      ((Closeds.mk (closure ({x} : Set X.left)) isClosed_closure : Closeds X.left) : Set X.left) y
    rw [h]
    exact Set.mem_univ _
  have he := (Order.coheight_eq_zero.mpr hm).symm.trans hx
  exact (Nat.ne_of_gt hp) (by simpa using he.symm)

/-- Traces on a patch of exactly the codimension-p component supports
used to define the algebraic cycle span. -/
def componentTrace (U : Opens (ComplexPoint X)) (p : Nat)
    (x : Subtype fun y : X.left => Order.coheight y = p) : Set (TopCat.of U) :=
  fun z => Membership.mem (cycleComponentAnalyticClosedSupport X x.val : Set (ComplexPoint X))
    z.val

set_option maxHeartbeats 1200000 in
/-- Every class in the genuine rational cycle span maps into the
singular support span indexed by the same codimension, on any patch. -/
theorem cycleSpan_onPatch (U : Opens (ComplexPoint X)) (p : Nat) (a : AmbientClass X (2*p))
    (ha : Membership.mem (algebraicCycleClassSpan X p) a) :
    Membership.mem (singularSupportSpan (TopCat.of U) (componentTrace X U p) (2*p))
      (ambientOnPatch X U (2*p) a) := by
  let S := singularSupportSpan (TopCat.of U) (componentTrace X U p) (2*p)
  have hle : algebraicCycleClassSpan X p <= S.comap (patchLinear X U (2*p)) := by
    unfold algebraicCycleClassSpan
    apply sSup_le
    intro M hM
    refine Exists.elim hM (fun x hx => ?_)
    refine Exists.elim hx (fun hp he => ?_)
    subst M
    rw [Submodule.span_singleton_le_iff_mem]
    let i : Subtype (fun y : X.left => Order.coheight y = p) := Subtype.mk x hp
    rw [Submodule.mem_comap, patchLinear_apply]
    exact (le_iSup (fun j => LinearMap.range
      (AlgebraicTopology.Singular.forgetSupport Rat (TopCat.of U) (componentTrace X U p j)
        (2*p))) i)
      (patch_lift_of_zero X U (cycleComponentAnalyticClosedSupport X x) (2*p)
        (cycleComponentSheafClass X x hp) (cycleComponent_on_complement X x hp _ le_rfl))
  have hm := Submodule.mem_comap.mp (hle ha)
  rw [patchLinear_apply] at hm
  exact hm

set_option maxHeartbeats 1200000 in
/-- A positive-codimension cycle combination vanishes on the complement
of one proper Zariski closed subset. No finite Betti hypothesis is needed. -/
theorem cycleSpan_vanishes_off_proper (U : Opens (ComplexPoint X)) {p : Nat} (hp : 0 < p)
    (a : AmbientClass X (2*p)) (ha : Membership.mem (algebraicCycleClassSpan X p) a) :
    Exists fun i => cohomologyMap Rat (2*p)
      (TopPair.ofSubset (X := TopCat.of U) (Compl.compl (patchSupports X U i))).hom
      (ambientOnPatch X U (2*p) a) = 0 := by
  apply (patch_support_iff_restrict_zero X U (2*p) _).mp
  have hle : singularSupportSpan (TopCat.of U) (componentTrace X U p) (2*p) <=
      singularSupportSpan (TopCat.of U) (patchSupports X U) (2*p) := by
    unfold singularSupportSpan
    apply iSup_le
    intro x
    let z := Closeds.mk (closure ({x.val} : Set X.left)) isClosed_closure
    let i : Subtype (fun y : Closeds X.left => Not (y = Top.top)) :=
      Subtype.mk z (component_proper X x.val hp x.property)
    exact le_iSup (fun j => LinearMap.range
      (AlgebraicTopology.Singular.forgetSupport Rat (TopCat.of U) (patchSupports X U j)
        (2*p))) i
  exact hle (cycleSpan_onPatch X U p a ha)

set_option maxHeartbeats 1200000 in
/-- A single detecting homology class movable off each codimension-p
component separates the given class from every rational cycle. -/
theorem not_algebraic_of_component_observer (U : Opens (ComplexPoint X)) (p : Nat)
    (a : AmbientClass X (2*p)) (c : Homology Rat (TopCat.of U) (2*p))
    (hc : avoidsSupports (TopCat.of U) (componentTrace X U p) (2*p) c)
    (ha : Not (cohomologyEquivDualHomology Rat (TopCat.of U) (2*p)
      (ambientOnPatch X U (2*p) a) c = 0)) :
    Not (Membership.mem (algebraicCycleClassSpan X p) a) :=
  fun h => ha ((avoidsSupports_iff (TopCat.of U) (componentTrace X U p) (2*p) c).mp hc _
    (cycleSpan_onPatch X U p a h))

end
end LegendreTensor.Hodge
