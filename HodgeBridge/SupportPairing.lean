/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CycleObserver
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sets.Closeds

/-!
# Support and evaluation on rational singular homology
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular

namespace LegendreTensor.Hodge

noncomputable section

-- ASCII spelling of Mathlib's middle exactness theorem (subscript two).
local macro "middleHomologyExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2082")

/-- Vanishing is equivalent to being represented inside the subspace. -/
theorem relativeProjection_eq_zero_iff (Y : TopPair.{0}) (n : Nat)
    (c : Homology Rat Y.fst n) :
    (relativeHomologyProjection Rat Y n).hom c = 0 <->
      Exists fun d : Homology Rat Y.snd n => homologyMap Rat n Y.hom d = c := by
  have he := middleHomologyExact (relativeChainShortComplex_shortExact Rat Y) n
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he c

/-- The ambient space is the top open and the subspace is the complement
of the closed support. -/
abbrev supportPair (X : CycleBase) (Z : Closeds (ComplexPoint X)) : TopPair.{0} :=
  openInclusionPair (TopCat.of (ComplexPoint X)) (Opens.infLELeft Top.top Z.compl)

/-- Rational cohomology with support used in the upstream cycle definition. -/
abbrev SupportedClass (X : CycleBase) (Z : Closeds (ComplexPoint X)) (n : Nat) :=
  TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) Z
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of Rat)) n

/-- The ambient rational constant-sheaf group of the Hodge statement. -/
abbrev AmbientClass (X : CycleBase) (n : Nat) :=
  CategoryTheory.Sheaf.H
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of Rat)) n

-- ASCII name for the canonical cokernel projection.
local macro "cokernelProjection" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0")

local macro "cokernelProjectionOfZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0_of_zero")

set_option maxHeartbeats 1800000 in
/-- At full support the inclusion of the empty open induces a zero
source on free sheaves, so forgetting support is an equivalence. -/
def fullSupportEquiv (X : CycleBase) (n : Nat) :
    AddEquiv (SupportedClass X Top.top n) (AmbientClass X n) := by
  let Y := TopCat.of (ComplexPoint X)
  let F := (TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of Rat)
  let W : Opens Y := (Top.top : Closeds Y).compl
  have hW : W = Bot.bot := by
    ext
    simp [W]
  let f := homOfLE (le_top : W <= Top.top)
  let q := cokernelProjection
    ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).map f)
  have hz : (CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology Y)).map f = 0 :=
    (TopCat.Sheaf.isZero_freeAbelianSheaf_of_eq_bot Y W hW).eq_of_src _ _
  haveI : IsIso q := cokernelProjectionOfZero hz
  exact (Abelian.Ext.precompAddEquiv (asIso q) F n).trans
    (CategoryTheory.Sheaf.H'.addEquivTerminal Limits.isTerminalTop F n)

set_option maxHeartbeats 1800000 in
/-- The forward map is exactly the upstream operation. -/
theorem fullSupportEquiv_apply (X : CycleBase) (n : Nat) (a : SupportedClass X Top.top n) :
    fullSupportEquiv X n a =
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat X Top.top n a := by
  rfl

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 2000000 in
/-- Compare the supported sheaf class with the relative singular class,
using the injective and singular resolutions of the constant sheaf. -/
def supportedSingularEquiv (Z : Closeds (ComplexPoint X)) (n : Nat) :
    AddEquiv (SupportedClass X Z n) (RelativeCohomology Rat (supportPair X Z) n) := by
  letI : forall V : Opens (ComplexPoint X), ParacompactSpace V := openParacompactSpace X
  exact (rationalSupportAddEquivSupportedInjectiveHomology X Z n).trans
    (((complexSupportedSingularInjectiveHomologyIso X Z.compl Top.top n).symm
      ).addCommGroupIsoToAddEquiv.trans
      (supportedRationalSingularSectionCohomologyEquivRelative
        (TopCat.of (ComplexPoint X)) Z.compl Top.top n))

set_option maxHeartbeats 2000000 in
/-- Map the ambient sheaf class to a singular class on the chosen patch
using the full-support comparison, then restrict along the open inclusion. -/
def ambientOnPatch (U : Opens (ComplexPoint X)) (n : Nat) (a : AmbientClass X n) :
    Cohomology Rat (TopCat.of U) n :=
  let Y := TopCat.of (ComplexPoint X)
  let j := (Opens.toTopCat Y).map (homOfLE (le_top : U <= Top.top))
  cohomologyMap Rat n j
    (relativeCohomologyToAbsolute Rat (supportPair X Top.top) n
      (supportedSingularEquiv X Top.top n ((fullSupportEquiv X n).symm a)))

/-- The rational pairing on relative homology for the closed support. -/
def supportedFunctional (Z : Closeds (ComplexPoint X)) (n : Nat) :
    AddEquiv (SupportedClass X Z n)
      (Module.Dual Rat (RelativeHomology Rat (supportPair X Z) n)) :=
  (supportedSingularEquiv X Z n).trans
    (relativeCohomologyEquivDualHomology Rat (supportPair X Z) n).toAddEquiv

/-- Evaluate the supported class on the relative image of an ambient cycle. -/
def supportedEvaluation (Z : Closeds (ComplexPoint X)) (n : Nat)
    (a : SupportedClass X Z n) :
    Module.Dual Rat (Homology Rat (supportPair X Z).fst n) :=
  (supportedFunctional X Z n a).comp (relativeHomologyProjection Rat (supportPair X Z) n).hom

/-- A cycle represented in the complement evaluates to zero. -/
theorem supportedEvaluation_off_support (Z : Closeds (ComplexPoint X)) (n : Nat)
    (a : SupportedClass X Z n) (c : Homology Rat (supportPair X Z).snd n) :
    supportedEvaluation X Z n a (homologyMap Rat n (supportPair X Z).hom c) = 0 := by
  rw [supportedEvaluation, LinearMap.comp_apply,
    (relativeProjection_eq_zero_iff (supportPair X Z) n _).mpr (Exists.intro c rfl), map_zero]

set_option maxHeartbeats 1600000 in
/-- Specialization to the normalized fundamental class used to generate
the actual algebraic cycle span. -/
theorem cycleComponentEvaluation_off_support (x : X.left) {p : Nat}
    (hx : Order.coheight x = p)
    (c : Homology Rat (supportPair X (cycleComponentAnalyticClosedSupport X x)).snd (2 * p)) :
    supportedEvaluation X (cycleComponentAnalyticClosedSupport X x) (2 * p)
      (cycleComponentSupportedInjectiveClass X x hx)
      (homologyMap Rat (2 * p) (supportPair X (cycleComponentAnalyticClosedSupport X x)).hom c)
      = 0 :=
  supportedEvaluation_off_support X _ _ _ c

/-- A homology class is invisible to every supported sheaf class exactly
when its relative image vanishes. No finiteness of Betti numbers is used. -/
theorem supportedEvaluation_vanishes_iff (Z : Closeds (ComplexPoint X)) (n : Nat)
    (c : Homology Rat (supportPair X Z).fst n) :
    (forall a, supportedEvaluation X Z n a c = 0) <->
      (relativeHomologyProjection Rat (supportPair X Z) n).hom c = 0 := by
  let z := (relativeHomologyProjection Rat (supportPair X Z) n).hom c
  constructor
  next =>
    intro h
    by_contra hn
    have hout : Not (Membership.mem (Bot.bot : Submodule Rat
        (RelativeHomology Rat (supportPair X Z) n)) z) :=
      fun hmem => hn (by simpa using hmem)
    refine Exists.elim (Submodule.exists_le_ker_of_notMem hout) (fun f hf => ?_)
    refine Exists.elim ((supportedFunctional X Z n).surjective f) (fun a ha => ?_)
    apply hf.1
    rw [<- ha]
    exact h a
  next =>
    intro he a
    rw [supportedEvaluation, LinearMap.comp_apply, he, map_zero]

/-- Relative homology periods determine the supported class uniquely. -/
theorem supportedClass_ext (Z : Closeds (ComplexPoint X)) (n : Nat)
    (a b : SupportedClass X Z n)
    (h : forall z, supportedFunctional X Z n a z = supportedFunctional X Z n b z) :
    a = b :=
  (supportedFunctional X Z n).injective (LinearMap.ext h)

set_option maxHeartbeats 2000000 in
/-- A sheaf class supported on the closed subvariety whose relative
periods are the normalized ones gives exactly its cycle class in the
upstream span after support is forgotten. -/
theorem forget_eq_cycleComponent_of_periods (x : X.left) {p : Nat} (hx : Order.coheight x = p)
    (a : SupportedClass X (cycleComponentAnalyticClosedSupport X x) (2 * p))
    (h : forall z, supportedFunctional X (cycleComponentAnalyticClosedSupport X x) (2 * p) a z =
      supportedFunctional X (cycleComponentAnalyticClosedSupport X x) (2 * p)
        (cycleComponentSupportedInjectiveClass X x hx) z) :
    AlgebraicGeometry.ComplexPoint.forgetSupport Rat X
      (cycleComponentAnalyticClosedSupport X x) (2 * p) a =
      cycleComponentSheafClass X x hx := by
  rw [supportedClass_ext X _ _ _ _ h]
  rfl

/-- Span of singular cohomology classes with one of the designated supports.
The family can include all proper algebraic supports in an affine open. -/
def singularSupportSpan {I : Type*} (Y : TopCat.{0}) (Z : I -> Set Y) (n : Nat) :
    Submodule Rat (Cohomology Rat Y n) :=
  iSup fun i => LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y (Z i) n)

/-- An observer is a single rational homology class, tested simultaneously
against every support by its image in relative homology. -/
def avoidsSupports {I : Type*} (Y : TopCat.{0}) (Z : I -> Set Y) (n : Nat)
    (c : Homology Rat Y n) : Prop :=
  forall i, (relativeHomologyProjection Rat (TopPair.ofSubset (Compl.compl (Z i))) n).hom c = 0

/-- Every relative image vanishes precisely when evaluation on the cycle
kills the span of all the supported classes. -/
theorem avoidsSupports_iff {I : Type*} (Y : TopCat.{0}) (Z : I -> Set Y) (n : Nat)
    (c : Homology Rat Y n) :
    avoidsSupports Y Z n c <->
      forall a, Membership.mem (singularSupportSpan Y Z n) a ->
        cohomologyEquivDualHomology Rat Y n a c = 0 := by
  let eval := (Module.Dual.eval Rat (Homology Rat Y n) c).comp
    (cohomologyEquivDualHomology Rat Y n).toLinearMap
  change _ <-> singularSupportSpan Y Z n <= LinearMap.ker eval
  rw [singularSupportSpan, iSup_le_iff]
  constructor
  next =>
    intro h i a ha
    refine Exists.elim ha (fun b hb => ?_)
    subst a
    change cohomologyEquivDualHomology Rat Y n
      (AlgebraicTopology.Singular.forgetSupport Rat Y (Z i) n b) c = 0
    rw [cohomologyEquivDualHomology_forgetSupport, h i, map_zero]
  next =>
    intro h i
    let P := TopPair.ofSubset (X := Y) (Compl.compl (Z i))
    let z := (relativeHomologyProjection Rat P n).hom c
    by_contra hn
    have hout : Not (Membership.mem (Bot.bot : Submodule Rat (RelativeHomology Rat P n)) z) :=
      fun hmem => hn (by simpa using hmem)
    refine Exists.elim (Submodule.exists_le_ker_of_notMem hout) (fun f hf => ?_)
    refine Exists.elim ((relativeCohomologyEquivDualHomology Rat P n).surjective f)
      (fun a ha => ?_)
    have hz := h i (LinearMap.mem_range_self
      (AlgebraicTopology.Singular.forgetSupport Rat Y (Z i) n) a)
    change cohomologyEquivDualHomology Rat Y n
      (AlgebraicTopology.Singular.forgetSupport Rat Y (Z i) n a) c = 0 at hz
    rw [cohomologyEquivDualHomology_forgetSupport] at hz
    apply hf.1
    rw [<- ha]
    exact hz

/-- With finite-dimensional rational homology, failure of support produces
one homology observer for the whole family, including infinite families. -/
theorem outside_support_iff_observer {I : Type*} (Y : TopCat.{0}) (Z : I -> Set Y) (n : Nat)
    [FiniteDimensional Rat (Homology Rat Y n)] (a : Cohomology Rat Y n) :
    Not (Membership.mem (singularSupportSpan Y Z n) a) <->
      Exists fun c : Homology Rat Y n => And (avoidsSupports Y Z n c)
        (Not (cohomologyEquivDualHomology Rat Y n a c = 0)) := by
  constructor
  next =>
    intro h
    refine Exists.elim (Submodule.exists_le_ker_of_notMem h) (fun f hf => ?_)
    let e := cohomologyEquivDualHomology Rat Y n
    refine Exists.elim ((Module.evalEquiv Rat (Homology Rat Y n)).surjective
      (f.comp e.symm.toLinearMap)) (fun c hc => ?_)
    have he (x : Cohomology Rat Y n) : cohomologyEquivDualHomology Rat Y n x c = f x := by
      have hx := DFunLike.congr_fun hc (e x)
      change e x c = f (e.symm (e x)) at hx
      rw [e.symm_apply_apply] at hx
      exact hx
    refine Exists.intro c (And.intro ((avoidsSupports_iff Y Z n c).mpr ?_) ?_)
    next =>
      intro x hx
      rw [he]
      exact hf.2 hx
    next => rw [he]; exact hf.1
  next =>
    intro h ha
    exact Exists.elim h (fun c hc => hc.2 ((avoidsSupports_iff Y Z n c).mp hc.1 a ha))

/-- For a single support, testing vanishing on the kernel of the
relative projection is sufficient for the existence of a supported
lift. This holds without a finite-dimensionality hypothesis. -/
theorem singular_lift_iff (Y : TopCat.{0}) (Z : Set Y) (n : Nat)
    (a : Cohomology Rat Y n) :
    Membership.mem (LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y Z n)) a
      <-> forall c : Homology Rat Y n,
        (relativeHomologyProjection Rat (TopPair.ofSubset (Compl.compl Z)) n).hom c = 0 ->
          cohomologyEquivDualHomology Rat Y n a c = 0 := by
  constructor
  next =>
    intro h c hc
    refine Exists.elim h (fun b hb => ?_)
    subst a
    rw [cohomologyEquivDualHomology_forgetSupport, hc, map_zero]
  next =>
    intro h
    let P := TopPair.ofSubset (X := Y) (Compl.compl Z)
    let pi := (relativeHomologyProjection Rat P n).hom
    let ev := cohomologyEquivDualHomology Rat Y n
    have hh : Membership.mem (LinearMap.range pi.dualMap) (ev a) := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator _).mpr (fun c hc => h c hc)
    refine Exists.elim hh (fun f hf => ?_)
    refine Exists.elim ((relativeCohomologyEquivDualHomology Rat P n).surjective f)
      (fun b hb => ?_)
    refine Exists.intro b (ev.injective (LinearMap.ext fun c => ?_))
    rw [<- hf]
    change cohomologyEquivDualHomology Rat Y n
        (AlgebraicTopology.Singular.forgetSupport Rat Y Z n b) c = f (pi c)
    rw [cohomologyEquivDualHomology_forgetSupport, <- hb]

set_option maxHeartbeats 900000 in
/-- The existence of a lift with a given support is exactly the
vanishing of restriction to its complement, even in infinite dimension. -/
theorem singular_lift_iff_restrict_zero (Y : TopCat.{0}) (Z : Set Y) (n : Nat)
    (a : Cohomology Rat Y n) :
    Membership.mem (LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y Z n)) a
      <-> cohomologyMap Rat n (TopPair.ofSubset (X := Y) (Compl.compl Z)).hom a = 0 := by
  let P := TopPair.ofSubset (X := Y) (Compl.compl Z)
  rw [singular_lift_iff]
  constructor
  next =>
    intro h
    apply (cohomologyEquivDualHomology Rat P.snd n).injective
    apply LinearMap.ext
    intro d
    rw [map_zero, LinearMap.zero_apply]
    refine (cohomologyEquivDualHomology_cohomologyMap Rat n P.hom a d).trans ?_
    exact h _ ((relativeProjection_eq_zero_iff P n _).mpr (Exists.intro d rfl))
  next =>
    intro h c hc
    refine Exists.elim ((relativeProjection_eq_zero_iff P n c).mp hc) (fun d hd => ?_)
    rw [<- hd]
    refine (cohomologyEquivDualHomology_cohomologyMap Rat n P.hom a d).symm.trans ?_
    have hz := congrArg (cohomologyEquivDualHomology Rat P.snd n) h
    rw [map_zero] at hz
    exact DFunLike.congr_fun hz d

set_option maxHeartbeats 900000 in
/-- Enlarging support preserves the existence of a lift. -/
theorem singular_support_mono (Y : TopCat.{0}) {Z W : Set Y} (n : Nat) (h : Z <= W) :
    LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y Z n) <=
      LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y W n) := by
  intro a ha
  rw [singular_lift_iff_restrict_zero] at ha
  rw [singular_lift_iff_restrict_zero]
  let j := TopPair.Hom.snd (supportInclusionPairMap Y h)
  let i := (TopPair.ofSubset (X := Y) (Compl.compl Z)).hom
  change cohomologyMap Rat n (CategoryStruct.comp j i) a = 0
  rw [cohomologyMap_comp]
  exact (congrArg (cohomologyMap Rat n j) ha).trans (map_zero _)

set_option maxHeartbeats 900000 in
/-- One observer can be represented off each designated support.
Each representative is allowed to depend on the support. -/
theorem avoidsSupports_iff_complement {I : Type*} (Y : TopCat.{0}) (Z : I -> Set Y)
    (n : Nat) (c : Homology Rat Y n) :
    avoidsSupports Y Z n c <-> forall i,
      let P := TopPair.ofSubset (X := Y) (Compl.compl (Z i))
      Exists fun d : Homology Rat P.snd n => homologyMap Rat n P.hom d = c :=
  by
    exact forall_congr' fun i =>
      relativeProjection_eq_zero_iff (TopPair.ofSubset (X := Y) (Compl.compl (Z i))) n c

set_option maxHeartbeats 900000 in
/-- The span for a directed family is already a union. -/
theorem supportSpan_iff_restrict_zero {I : Type*} [Nonempty I]
    (Y : TopCat.{0}) (Z : I -> Set Y) (h : Directed (fun A B => A <= B) Z)
    (n : Nat) (a : Cohomology Rat Y n) :
    Membership.mem (singularSupportSpan Y Z n) a <->
      Exists fun i =>
        cohomologyMap Rat n (TopPair.ofSubset (X := Y) (Compl.compl (Z i))).hom a = 0 := by
  have hd : Directed (fun A B => A <= B)
      (fun i => LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y (Z i) n)) := by
    intro i j
    refine Exists.elim (h i j) (fun k hk => ?_)
    exact Exists.intro k (And.intro (singular_support_mono Y n hk.1)
      (singular_support_mono Y n hk.2))
  rw [singularSupportSpan, Submodule.mem_iSup_of_directed _ hd]
  exact exists_congr fun i => singular_lift_iff_restrict_zero Y (Z i) n a

set_option maxHeartbeats 1000000 in
/-- For any finite decomposition of a detected multiple, the same observer
detects a summand whose support is contained in no member of the family. -/
theorem exists_detected_summand {I : Type*} (Y : TopCat.{0}) (Z : I -> Set Y) (n : Nat)
    (c : Homology Rat Y n) (hc : avoidsSupports Y Z n c)
    (a : Cohomology Rat Y n) (ha : Not (cohomologyEquivDualHomology Rat Y n a c = 0))
    {J : Type} (s : Finset J) (D : J -> Set Y) (b : J -> Cohomology Rat Y n)
    (hb : forall j, Membership.mem s j ->
      Membership.mem (LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y (D j) n))
        (b j))
    (r : Rat) (hr : Not (r = 0)) (hs : s.sum b = HSMul.hSMul r a) :
    Exists fun j => And (Membership.mem s j)
      (And (Not (cohomologyEquivDualHomology Rat Y n (b j) c = 0))
        (forall i, Not (D j <= Z i))) := by
  let ev := (Module.Dual.eval Rat (Homology Rat Y n) c).comp
    (cohomologyEquivDualHomology Rat Y n).toLinearMap
  have hsum : Not (s.sum (fun j => ev (b j)) = 0) := by
    rw [<- map_sum, hs, map_smul, smul_eq_mul]
    exact mul_ne_zero hr ha
  refine Exists.elim (Finset.exists_ne_zero_of_sum_ne_zero hsum) (fun j hj => ?_)
  refine Exists.intro j (And.intro hj.1 (And.intro hj.2 ?_))
  intro i hi
  apply hj.2
  apply (avoidsSupports_iff Y Z n c).mp hc
  exact (le_iSup (fun k =>
    LinearMap.range (AlgebraicTopology.Singular.forgetSupport Rat Y (Z k) n)) i)
      (singular_support_mono Y n hi (hb j hj.1))

/-- The algebraic supports used for a patch of complex points are
intersections with proper Zariski closed subsets of the ambient variety. -/
def patchSupports (U : Opens (ComplexPoint X))
    (S : Subtype fun Z : Closeds X.left => Not (Z = Top.top)) :
    Set (TopCat.of U) :=
  fun y => Membership.mem (S.val : Set X.left) (Point.underlying y.val)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
set_option maxHeartbeats 1300000 in
/-- One rational observer for all proper algebraic supports on a patch.
The finite-dimensional hypothesis is on its actual singular homology. -/
theorem outside_patch_support_iff_observer (U : Opens (ComplexPoint X)) (p : Nat)
    [FiniteDimensional Rat (Homology Rat (TopCat.of U) (2*p))]
    (a : Cohomology Rat (TopCat.of U) (2*p)) :
    Not (Membership.mem (singularSupportSpan (TopCat.of U) (patchSupports X U) (2*p)) a) <->
      Exists fun c : Homology Rat (TopCat.of U) (2*p) =>
        And (avoidsSupports (TopCat.of U) (patchSupports X U) (2*p) c)
          (Not (cohomologyEquivDualHomology Rat (TopCat.of U) (2*p) a c = 0)) :=
  outside_support_iff_observer (TopCat.of U) (patchSupports X U) (2*p) a

omit [Smooth X.hom] [IsProjective X.hom] in
set_option maxHeartbeats 1300000 in
/-- Membership in the support span is equivalent to vanishing outside
one proper Zariski closed subset. No finiteness assumption is needed. -/
theorem patch_support_iff_restrict_zero (U : Opens (ComplexPoint X)) (n : Nat)
    (a : Cohomology Rat (TopCat.of U) n) :
    Membership.mem (singularSupportSpan (TopCat.of U) (patchSupports X U) n) a <->
      Exists fun i => cohomologyMap Rat n
        (TopPair.ofSubset (X := TopCat.of U) (Compl.compl (patchSupports X U i))).hom a = 0 := by
  have hbot : Not ((Bot.bot : Closeds X.left) = Top.top) := by
    intro he
    refine Nonempty.elim (inferInstance : Nonempty X.left) (fun x => ?_)
    have hx : Membership.mem ((Bot.bot : Closeds X.left) : Set X.left) x := by
      rw [he]
      exact Set.mem_univ _
    exact hx
  let _ : Nonempty (Subtype fun Z : Closeds X.left => Not (Z = Top.top)) :=
    Nonempty.intro (Subtype.mk Bot.bot hbot)
  apply supportSpan_iff_restrict_zero
  intro A B
  have hp : Not (Max.max A.val B.val = Top.top) := by
    intro he
    have hh := isPreirreducible_iff_isClosed_union_isClosed.mp
      (@PreirreducibleSpace.isPreirreducible_univ X.left _ _)
        A.val B.val A.val.isClosed B.val.isClosed
    have hu : Set.univ <= ((Max.max A.val B.val : Closeds X.left) : Set X.left) := by
      rw [he]
      exact le_rfl
    exact Or.elim (hh hu) (fun h => A.property (top_unique h)) (fun h => B.property (top_unique h))
  refine Exists.intro (Subtype.mk (Max.max A.val B.val) hp) ?_
  exact And.intro (fun _ hy => Or.inl hy) (fun _ hy => Or.inr hy)

set_option maxHeartbeats 1600000 in
/-- If the restriction of an ambient class stays nonzero off each
proper algebraic subset, a single rational homology class detects it.
Only the representative in each complement depends on the subset. -/
theorem ambient_failure_iff_movable (U : Opens (ComplexPoint X)) (p : Nat)
    [FiniteDimensional Rat (Homology Rat (TopCat.of U) (2*p))]
    (a : AmbientClass X (2*p)) :
    let Y := TopCat.of U
    let b := ambientOnPatch X U (2*p) a
    (forall i, Not (cohomologyMap Rat (2*p)
      (TopPair.ofSubset (X := Y) (Compl.compl (patchSupports X U i))).hom b = 0)) <->
    Exists fun c : Homology Rat Y (2*p) =>
      And (forall i,
        let P := TopPair.ofSubset (X := Y) (Compl.compl (patchSupports X U i))
        Exists fun d : Homology Rat P.snd (2*p) =>
          homologyMap Rat (2*p) P.hom d = c)
        (Not (cohomologyEquivDualHomology Rat Y (2*p) b c = 0)) := by
  intro Y b
  exact (not_exists.symm.trans (not_congr
    (patch_support_iff_restrict_zero X U (2*p) b)).symm).trans
    ((outside_patch_support_iff_observer X U p b).trans (exists_congr fun c =>
      and_congr_left' (avoidsSupports_iff_complement Y (patchSupports X U) (2*p) c)))

end

end LegendreTensor.Hodge
