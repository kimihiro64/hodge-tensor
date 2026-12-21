/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.FundamentalClass
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import Other.AlgebraicGeometry.Cycle.Local.LocalHomology
import Other.AlgebraicGeometry.Cycle.SmoothPair.CoclassNonzero

/-!
# Generation of the group with support on an integral component

The sheaves in the definition take values in abelian groups. Keep
denominators explicit during the passage from germs to sections.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite AlgebraicTopology.Singular
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopCat.Presheaf

namespace LegendreTensor.Hodge
noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Every element of the supported stalk has a relative representative. -/
theorem relative_representative (T : TopCat.{0}) (S : Set T) (n : Nat) (x : T)
    (a : (supportRelativeCohomologySheaf T S n).presheaf.stalk x) :
    Exists fun U : Opens T => Exists fun hx : Membership.mem U x =>
      Exists fun c => supportRelativeCohomologyGerm T S n U x hx c = a := by
  let F := supportRelativeCohomologyPresheaf T S n
  let u := supportRelativeCohomologyToSheaf T S n
  let f := (stalkFunctor AddCommGrpCat x).map u
  have : IsIso f := stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat F
  refine Exists.elim ((ConcreteCategory.bijective_of_isIso f).2 a) (fun b hb => ?_)
  refine Exists.elim (F.exists_germ_eq b) (fun U hU => ?_)
  refine Exists.elim hU (fun hx hc => ?_)
  refine Exists.elim hc (fun c he => ?_)
  refine Exists.intro U (Exists.intro hx (Exists.intro c ?_))
  exact (stalkFunctor_map_germ_apply U x hx u c).symm.trans ((congrArg f he).trans hb)

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero integer cannot kill a nonzero relative germ. -/
theorem germ_zsmul_ne_zero (T : TopCat.{0}) (S : Set T) (n : Nat) (x : T)
    (a : (supportRelativeCohomologySheaf T S n).presheaf.stalk x)
    (ha : Not (a = 0)) (k : Int) (hk : Not (k = 0)) : Not (HSMul.hSMul k a = 0) := by
  refine Exists.elim (relative_representative T S n x a) (fun U hU => ?_)
  refine Exists.elim hU (fun hx hc => ?_)
  refine Exists.elim hc (fun c he => ?_)
  subst a
  intro h
  have hz : supportRelativeCohomologyGerm T S n U x hx (HSMul.hSMul k c) = 0 := by
    simpa only [supportRelativeCohomologyGerm, map_zsmul] using h
  refine Exists.elim ((supportRelativeCohomologyGerm_eq_zero_iff T S n U x hx _).mp hz)
    (fun W hW => ?_)
  refine Exists.elim hW (fun e he => ?_)
  apply ha
  apply (supportRelativeCohomologyGerm_eq_zero_iff T S n U x hx c).mpr
  refine Exists.intro W (Exists.intro e (And.intro he.1 ?_))
  have h0 := he.2
  rw [map_zsmul, <- Int.cast_smul_eq_zsmul Rat] at h0
  exact (smul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hk)

section Smooth

variable (X Y : Over (Spec (CommRingCat.of Complex))) (i : Quiver.Hom Y X) (m d : Nat)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left]

/-- On every normal neighborhood the rational multiplier is evaluation
on the normalized relative homology generator. -/
theorem normal_multiple (z : ComplexPoint Y) (V : Opens (ComplexPoint X))
    (hz : Membership.mem V (Point.map i z))
    (a : RelativeCohomology Rat (smoothClosedSupportNeighborhoodPair X Y i m d z V hz)
      (2 * (d - m))) :
    Exists fun q : Rat =>
      a = HSMul.hSMul q (smoothClosedSupportNormalCoclass X Y i m d z V hz) := by
  let D := relativeCohomologyEquivDualHomology Rat
    (smoothClosedSupportNeighborhoodPair X Y i m d z V hz) (2 * (d - m))
  let u := smoothClosedSupportNormalClass X Y i m d z V hz
  let t := smoothClosedSupportNormalCoclass X Y i m d z V hz
  have one : D t u = 1 := smoothClosedSupportNormalCoclass_apply_class X Y i m d z V hz
  refine Exists.intro (D a u) ?_
  apply D.injective
  apply LinearMap.ext
  intro v
  have h : Membership.mem (Submodule.span Rat {u}) v := by
    rw [show Submodule.span Rat {u} = Top.top from
      span_smoothClosedSupportNormalClass_eq_top X Y i m d z V hz]
    exact Submodule.mem_top
  refine Exists.elim (Submodule.mem_span_singleton.mp h) (fun r hr => ?_)
  rw [<- hr, map_smul, map_smul, map_smul D]
  change HSMul.hSMul r (D a u) = HSMul.hSMul r ((HSMul.hSMul (D a u) (D t)) u)
  simp only [LinearMap.smul_apply, one, smul_eq_mul, mul_one]

local notation "F" => smoothClosedSupportCoclassSheaf X Y i m d
local notation "eta" => smoothClosedSupportCoclassSection X Y i m d

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every supported germ is proportional to the normal section.
The numerator can be zero only for a zero germ. -/
theorem germ_multiple (z : ComplexPoint Y)
    (a : (F).presheaf.stalk (Point.map i z)) :
    Exists fun k : Int => Exists fun l : Int =>
      Not (k = 0) /\
      HSMul.hSMul k a = HSMul.hSMul l ((F).presheaf.germ Top.top (Point.map i z) trivial eta) := by
  let T := TopCat.of (ComplexPoint X)
  let S := Set.range (Point.map i)
  let n := 2 * (d - m)
  let x := Point.map i z
  refine Exists.elim (relative_representative T S n x a) (fun V hV => ?_)
  refine Exists.elim hV (fun hz hc => ?_)
  refine Exists.elim hc (fun c he => ?_)
  let U := smoothClosedSupportNeighborhood X Y i m d z V hz
  have hU : Membership.mem U x := mem_smoothClosedSupportNeighborhood X Y i m d z V hz
  have e : U <= V := smoothClosedSupportNeighborhood_le X Y i m d z V hz
  let b := relativeCohomologyMap Rat n (neighborhoodSupportInclusionPairMap
    (W := (U : Set T)) (V := (V : Set T)) e S) c
  let u := smoothClosedSupportNormalCoclass X Y i m d z V hz
  have eq : supportRelativeCohomologyGerm T S n U x hU b = a :=
    (supportRelativeCohomologyGerm_restrict T S n e x hU c).trans he
  have eu : (F).presheaf.germ Top.top x trivial eta =
      supportRelativeCohomologyGerm T S n U x hU u :=
    smoothClosedSupportCoclassSection_germ_eq_normalCoclass X Y i m d z V hz
  refine Exists.elim (normal_multiple X Y i m d z V hz b) (fun q hq => ?_)
  have rel : HSMul.hSMul (q.den : Int) b = HSMul.hSMul q.num u := by
    rw [<- Int.cast_smul_eq_zsmul Rat, <- Int.cast_smul_eq_zsmul Rat, hq, smul_smul,
      Int.cast_natCast, Rat.den_mul_eq_num]
  refine Exists.intro (q.den : Int) (Exists.intro q.num
    (And.intro (Int.ofNat_ne_zero.mpr q.den_ne_zero) ?_))
  rw [<- eq, eu]
  have h := congrArg (supportRelativeCohomologyGerm T S n U x hU) rel
  simpa only [supportRelativeCohomologyGerm, map_zsmul] using h

omit [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] in
/-- Equality of two germs of global support sections holds on an open
subset of the smooth subvariety. -/
theorem open_germ_eq (a b : (F).presheaf.obj (op Top.top)) :
    IsOpen {z : ComplexPoint Y |
      (F).presheaf.germ Top.top (Point.map i z) trivial a =
        (F).presheaf.germ Top.top (Point.map i z) trivial b} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  let G := (F).presheaf
  refine Exists.elim (G.germ_eq (Point.map i z) (U := Top.top) (V := Top.top)
    trivial trivial a b hz) (fun W hW => ?_)
  refine Exists.elim hW (fun hw hu => ?_)
  refine Exists.elim hu (fun u hv => ?_)
  refine Exists.elim hv (fun v he => ?_)
  refine Exists.intro (Set.preimage (Point.map i) (W : Set (ComplexPoint X)))
    (And.intro ?_ (And.intro (W.isOpen.preimage (Point.continuous_map i)) hw))
  intro y hy
  refine (G.germ_res_apply u (Point.map i y) hy a).symm.trans ?_
  rw [he]
  exact G.germ_res_apply v (Point.map i y) hy b

set_option maxHeartbeats 1300000 in
/-- A supported section vanishing at one point of the connected
smooth support is zero, including at points off the support. -/
theorem section_eq_zero_of_germ [PreconnectedSpace (ComplexPoint Y)]
    (a : (F).presheaf.obj (op Top.top)) (z : ComplexPoint Y)
    (hz : (F).presheaf.germ Top.top (Point.map i z) trivial a = 0) : a = 0 := by
  let g := fun y : ComplexPoint Y => (F).presheaf.germ Top.top (Point.map i y) trivial
  let Z := {y : ComplexPoint Y | g y a = 0}
  let T := TopCat.of (ComplexPoint X)
  let S := Set.range (Point.map i)
  let n := 2 * (d - m)
  have nz (y : ComplexPoint Y) : Not (g y eta = 0) := by
    have h := smoothClosedSupportCoclassSection_germ_eq_normalCoclass X Y i m d y Top.top trivial
    exact fun h0 => smoothClosedSupportNormalCoclassGerm_ne_zero X Y i m d y Top.top trivial
      (h.symm.trans h0)
  have ho : IsOpen Z := by
    simpa only [Z, g, map_zero] using open_germ_eq X Y i m d a 0
  have hc : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    refine Exists.elim (germ_multiple X Y i m d y (g y a)) (fun k hk => ?_)
    refine Exists.elim hk (fun l hl => ?_)
    have hne : Not (l = 0) := by
      intro he
      exact germ_zsmul_ne_zero T S n _ _ hy k hl.1
        (hl.2.trans (by rw [he, zero_smul]))
    refine Exists.intro _ (And.intro ?_
      (And.intro (open_germ_eq X Y i m d (HSMul.hSMul k a) (HSMul.hSMul l eta)) ?_))
    next =>
      intro v hv h0
      change g v a = 0 at h0
      change g v (HSMul.hSMul k a) = g v (HSMul.hSMul l eta) at hv
      rw [map_zsmul, map_zsmul, h0, smul_zero] at hv
      exact germ_zsmul_ne_zero T S n _ _ (nz v) l hne hv.symm
    next =>
      change g y (HSMul.hSMul k a) = g y (HSMul.hSMul l eta)
      rw [map_zsmul, map_zsmul]
      exact hl.2
  have all : Z = Set.univ := (isClopen_iff.mp (And.intro hc ho)).resolve_left
    (Set.nonempty_iff_ne_empty.mp (Exists.intro z hz))
  apply TopCat.Presheaf.section_ext (F)
  intro x hx
  rw [map_zero]
  by_cases h : Membership.mem S x
  next =>
    refine Exists.elim h (fun y hy => ?_)
    subst x
    have mem : Membership.mem Z y := by rw [all]; exact Set.mem_univ y
    exact mem
  next =>
    have cs : IsClosed S := (isClosedEmbedding_map_of_closedImmersion i).isClosed_range
    refine Exists.elim (relative_representative T S n x
      ((F).presheaf.germ Top.top x hx a)) (fun U hU => ?_)
    refine Exists.elim hU (fun hu ha => ?_)
    refine Exists.elim ha (fun c he => ?_)
    exact he.symm.trans (supportRelativeCohomologyGerm_eq_zero_of_not_mem T S n cs U x hu h c)

set_option maxHeartbeats 1250000 in
/-- At the purity degree all global sections are rational multiples
of the chosen normal orientation, with denominators cleared. -/
theorem smooth_section_multiple [ConnectedSpace (ComplexPoint Y)]
    (a : (F).presheaf.obj (op Top.top)) :
    Exists fun k : Int => Exists fun l : Int =>
      Not (k = 0) /\ HSMul.hSMul k a = HSMul.hSMul l eta := by
  refine Nonempty.elim (inferInstance : Nonempty (ComplexPoint Y)) (fun z => ?_)
  let g := (F).presheaf.germ Top.top (Point.map i z) trivial
  refine Exists.elim (germ_multiple X Y i m d z (g a)) (fun k hk => ?_)
  refine Exists.elim hk (fun l hl => ?_)
  refine Exists.intro k (Exists.intro l (And.intro hl.1 ?_))
  apply sub_eq_zero.mp
  apply section_eq_zero_of_germ X Y i m d _ z
  rw [map_sub, map_zsmul, map_zsmul]
  exact sub_eq_zero.mpr hl.2

end Smooth

-- The inclusion of the reduced closure.
local macro "componentInclusion" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry "cycleComponent\u03b9")

local macro "immersionOf" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.Opens "\u03b9")

variable (X : Over (Spec (CommRingCat.of Complex))) [IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom] (x : X.left)

/-- The reduced integral closure has a dense smooth locus, whose complex points are connected. -/
theorem smoothComponent_connected {p : Nat} (hx : Order.coheight x = p) :
    ConnectedSpace (ComplexPoint (cycleComponentSmoothLocusOver X x)) := by
  let f := CategoryStruct.comp (componentInclusion X.left x) X.hom
  let U := f.smoothLocus
  have hu : Nonempty U := f.dense_smoothLocus_of_perfectField.nonempty.to_subtype
  let Y := cycleComponentSmoothLocusOver X x
  have : Nonempty Y.left := hu
  have : IsIntegral Y.left := isIntegral_of_isOpenImmersion (immersionOf U)
  have hs : SmoothOfRelativeDimension (dim X.left - p) Y.hom :=
    cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  have : IsLocallyNoetherian Y.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : Smooth Y.hom := hs.smooth
  exact AlgebraicGeometry.ComplexPoint.connectedSpace Y

/-- Open transport is additive and invertible, including the identification
of the image of the top open with the chosen ambient open. -/
def supportOpenEquiv {A B : TopCat.{0}} (f : Quiver.Hom B A)
    (hf : Topology.IsOpenEmbedding f) (S : Set A) (T : Set B) (h : Set.preimage f S = T)
    (n : Nat) (U : Opens A) (hu : hf.functor.obj Top.top = U) :
    AddEquiv ((supportRelativeCohomologySheaf B T n).presheaf.obj (op Top.top))
      ((supportRelativeCohomologySheaf A S n).presheaf.obj (op U)) := by
  let e := (sheafToPresheaf (Opens.grothendieckTopology B) AddCommGrpCat).mapIso
    (supportRelativeCohomologySheafOpenIso f hf S T h n)
  let g := (supportRelativeCohomologySheaf A S n).presheaf.mapIso (eqToIso hu.symm).op
  exact (e.app (op Top.top)).addCommGroupIsoToAddEquiv.trans g.addCommGroupIsoToAddEquiv

theorem supportOpenEquiv_apply {A B : TopCat.{0}} (f : Quiver.Hom B A)
    (hf : Topology.IsOpenEmbedding f) (S : Set A) (T : Set B) (h : Set.preimage f S = T)
    (n : Nat) (U : Opens A) (hu : hf.functor.obj Top.top = U) (v) :
    supportOpenEquiv f hf S T h n U hu v =
      supportRelativeCohomologySectionOnOpen f hf S T h n U hu v := by
  rfl

set_option maxHeartbeats 1400000 in
/-- The section on the smooth closed lift spans after clearing a denominator. -/
theorem closedLift_multiple {p : Nat} (hx : Order.coheight x = p)
    (a : (supportRelativeCohomologySheaf
      (TopCat.of (ComplexPoint (cycleComponentSmoothLocusAmbientOpenOver X x)))
      (Set.range (Point.map (cycleComponentSmoothLocusClosedLiftOver X x))) (2 * p)
      ).presheaf.obj (op Top.top)) :
    Exists fun k : Int => Exists fun l : Int =>
      Not (k = 0) /\ HSMul.hSMul k a =
        HSMul.hSMul l (cycleComponentSmoothClosedLiftCoclassSection X x hx) := by
  let Y := cycleComponentSmoothLocusOver X x
  let A := cycleComponentSmoothLocusAmbientOpenOver X x
  let i := cycleComponentSmoothLocusClosedLiftOver X x
  let H := fun n : Nat => (supportRelativeCohomologySheaf (TopCat.of (ComplexPoint A))
    (Set.range (Point.map i)) (2 * n)).presheaf.obj (op Top.top)
  let D := fun (n : Nat) (u : H n) => forall b : H n, Exists fun k : Int =>
    Exists fun l : Int => Not (k = 0) /\ HSMul.hSMul k b = HSMul.hSMul l u
  have move (r t : Nat) (e : r = t) (u : H r) (hu : D r u) : D t (e.rec u) := by
    subst t
    exact hu
  have : ConnectedSpace (ComplexPoint Y) := smoothComponent_connected X x hx
  have : SmoothOfRelativeDimension (dim X.left - p) Y.hom :=
    cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  exact move _ _ (cycleComponentSmoothClosedLift_codimension X x hx)
    (smoothClosedSupportCoclassSection A Y i (dim X.left - p) (dim X.left))
    (smooth_section_multiple A Y i (dim X.left - p) (dim X.left)) a

set_option maxHeartbeats 1700000 in
/-- For any integral component, even with singular boundary, every
class with that support in degree twice the codimension is a rational
multiple of the actual normalized supported class. -/
theorem supported_component_multiple {p : Nat} (hx : Order.coheight x = p)
    (a : CycleComponentSupportedCohomology X x p) :
    Exists fun k : Int => Exists fun l : Int =>
      Not (k = 0) /\ HSMul.hSMul k a =
        HSMul.hSMul l (cycleComponentSupportedInjectiveClass X x hx) := by
  let E := cycleComponentSupportedClassNormalizationIso X x hx
  let I := supportOpenEquiv (cycleComponentSmoothClosedLiftAmbientMap X x)
    (cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x)
    (cycleComponentSupport X x)
    (Set.range (Point.map (cycleComponentSmoothLocusClosedLiftOver X x)))
    (cycleComponentSmoothClosedLiftAmbientMap_support X x)
    (2 * p) (cycleComponentSmoothSupportAmbientOpen X x)
    (cycleComponentSmoothClosedLiftAmbientMap_imageOpen X x)
  let t := cycleComponentSmoothClosedLiftCoclassSection X x hx
  have move : E (cycleComponentSupportedInjectiveClass X x hx) = I t := by
    change E (E.symm (cycleComponentSmoothSupportCoclassSection X x hx)) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine Exists.elim (closedLift_multiple X x hx (I.symm (E a))) (fun k hk => ?_)
  refine Exists.elim hk (fun l hl => ?_)
  refine Exists.intro k (Exists.intro l (And.intro hl.1 ?_))
  apply E.injective
  rw [map_zsmul, map_zsmul, move]
  have h := congrArg I hl.2
  rw [map_zsmul, map_zsmul, AddEquiv.apply_symm_apply] at h
  exact h

end
end LegendreTensor.Hodge
