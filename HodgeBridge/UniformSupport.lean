/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ClosedSupports

/-!
# One open complement for all classes

The algebraic cycle span is the kernel of restriction to a single open.
One choice of open simultaneously minimizes the rank on every subspace.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

set_option maxHeartbeats 700000 in
private theorem patchPair {T : TopCat.{0}} (P : TopPair.{0})
    (j : Quiver.Hom T P.fst) (n : Nat) (a : RelativeCohomology Rat P n)
    (d : Homology Rat T n) :
    cohomologyEquivDualHomology Rat T n
        (cohomologyMap Rat n j (relativeCohomologyToAbsolute Rat P n a)) d =
      relativeCohomologyEquivDualHomology Rat P n a
        ((relativeHomologyProjection Rat P n).hom (homologyMap Rat n j d)) :=
  (cohomologyEquivDualHomology_cohomologyMap Rat n j _ d).trans
    (cohomologyEquivDualHomology_relativeCohomologyToAbsolute Rat P n a _)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 3600 in
private theorem patch_global (n : Nat) (v : AmbientClass X n)
    (U : Opens (TopCat.of (ComplexPoint X)))
    (b : Homology Rat ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj U) n) :
    cohomologyEquivDualHomology Rat (TopCat.of U) n (ambientOnPatch X U n v) b =
      periodEquiv X n v (openHomologyMap n (show U <= Top.top from le_top) b) := by
  let Y := TopCat.of (ComplexPoint X)
  let j := (Opens.toTopCat Y).map (homOfLE (show U <= Top.top from le_top))
  let P := supportPair X Top.top
  let a := (fullSupportEquiv X n).symm v
  let c := supportedSingularEquiv X Top.top n a
  have h := patchPair P j n c b
  have g := periodEquiv_apply X n v (openHomologyMap n (show U <= Top.top from le_top) b)
  dsimp only [supportedEvaluation, supportedFunctional, AddEquiv.trans_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toAddEquiv] at g
  unfold ambientOnPatch
  exact h.trans g.symm

set_option maxHeartbeats 900000 in
private theorem vanishing_iff_periods (n : Nat) (v : AmbientClass X n)
    (U : Opens (TopCat.of (ComplexPoint X))) :
    ambientOnPatch X U n v = 0 <->
      forall b : Homology Rat (supportPair X Top.top).fst n,
        representedIn n U Top.top b -> periodEquiv X n v b = 0 := by
  let ev := cohomologyEquivDualHomology Rat (TopCat.of U) n
  constructor
  next =>
    intro h b hb
    refine Exists.elim hb (fun _ hr => Exists.elim hr (fun a ha => ?_))
    have e : ev (ambientOnPatch X U n v) a = ev 0 a := congrArg (fun x => ev x a) h
    have eq : ev 0 a = 0 := DFunLike.congr_fun (map_zero ev) a
    exact (congrArg (periodEquiv X n v) ha.symm).trans
      ((patch_global X n v U a).symm.trans (e.trans eq))
  next =>
    intro h
    apply ev.injective
    refine Eq.trans ?_ (map_zero ev).symm
    apply LinearMap.ext
    intro b
    exact (patch_global X n v U b).trans (h _ (Exists.intro le_top (Exists.intro b rfl)))

variable (p : Nat)

/-- Image of homology from the open complement in degree twice p. -/
def outsideImage (Z : Closeds X.left) : Submodule Rat (PeriodDomain X p) :=
  LinearMap.range (openHomologyMap (Y := TopCat.of (ComplexPoint X)) (2*p)
    (show outside X Z <= Top.top from le_top))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem bothDeep {A B : Closeds X.left}
    (h : codimAtLeast X p A) (k : codimAtLeast X p B) : codimAtLeast X p (Max.max A B) := by
  intro y hy
  exact Or.elim hy (h y) (k y)

theorem outsideImage_anti {A B : Closeds X.left} (h : A <= B) :
    outsideImage X p B <= outsideImage X p A := by
  have j : outside X B <= outside X A := by
    intro z hz
    exact And.intro trivial fun mem => hz.2 (h mem)
  intro b hb
  unfold outsideImage at *
  refine Exists.elim (LinearMap.mem_range.mp hb) (fun c hc => ?_)
  refine LinearMap.mem_range.mpr (Exists.intro (openHomologyMap (2*p) j c) ?_)
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) j
    (show outside X A <= Top.top from le_top)) c).symm.trans hc

/-- Finite Betti dimension lets one closed set attain the smallest image
among the homology maps from all admissible complements. -/
theorem least_outside_image :
    Exists fun Z : Closeds X.left => codimAtLeast X p Z /\
      forall W, codimAtLeast X p W -> outsideImage X p Z <= outsideImage X p W := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let d (Z) := Module.finrank Rat (outsideImage X p Z)
  have possible : Exists fun n : Nat =>
      Exists fun Z : Closeds X.left => codimAtLeast X p Z /\ d Z = n :=
    Exists.intro (d Bot.bot) (Exists.intro Bot.bot
      (And.intro (fun _ h => False.elim h) rfl))
  refine Exists.elim (Nat.find_spec possible) (fun Z hZ => ?_)
  refine Exists.intro Z (And.intro hZ.1 ?_)
  intro W hw
  have min : d Z <= d (Max.max Z W) := by
    rw [hZ.2]
    exact Nat.find_min' possible (Exists.intro (Max.max Z W)
      (And.intro (bothDeep X p hZ.1 hw) rfl))
  have eq := Submodule.eq_of_le_of_finrank_le (outsideImage_anti X p
    (show Z <= Max.max Z W from le_sup_left)) min
  exact eq.ge.trans (outsideImage_anti X p le_sup_right)

theorem patch_zero_iff_supported (Z : Closeds X.left) (v : AmbientClass X (2*p)) :
    ambientOnPatch X (outside X Z) (2*p) v = 0 <->
      Exists fun c : SupportedClass X (analyticSupport X Z) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) c = v :=
  (vanishing_iff_periods X _ v (outside X Z)).trans
    (supported_iff_off_periods X p Z v).symm

private theorem represented_iff_image (Z : Closeds X.left) (b : PeriodDomain X p) :
    representedIn (2*p) (outside X Z) Top.top b <-> Membership.mem (outsideImage X p Z) b :=
  Iff.intro (fun h => h.choose_spec) (fun h => Exists.intro le_top h)

/-- A single restriction map has the entire algebraic cycle span
as its kernel. The open is fixed before choosing an ambient class. -/
theorem one_complement :
    Exists fun Z : Closeds X.left => codimAtLeast X p Z /\
      forall v : AmbientClass X (2*p), ambientOnPatch X (outside X Z) (2*p) v = 0 <->
        Membership.mem (algebraicCycleClassSpan X p) v := by
  refine Exists.elim (least_outside_image X p) (fun Z hZ => ?_)
  refine Exists.intro Z (And.intro hZ.1 ?_)
  intro v
  constructor
  next =>
    intro h
    exact algebraic_of_closed_support X p v (Exists.intro Z (And.intro hZ.1
      ((patch_zero_iff_supported X p Z v).mp h)))
  next =>
    intro h
    refine Exists.elim ((algebraic_iff_closed_support X p v).mp h) (fun W hW => ?_)
    apply (vanishing_iff_periods X _ v (outside X Z)).mpr
    intro b hb
    have mem := hZ.2 W hW.1 ((represented_iff_image X p Z b).mp hb)
    exact (supported_iff_off_periods X p W v).mp hW.2 b
      ((represented_iff_image X p W b).mpr mem)

/-- One algebraic closed support for all rational Hodge classes at
each fixed variety and codimension. -/
theorem hodge_iff_one_complement :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), Exists fun Z : Closeds Y.left => codimAtLeast Y q Z /\
          forall v : hodgeClasses Rat Y q, ambientOnPatch Y (outside Y Z) (2*q) v.val = 0 := by
  constructor
  next =>
    intro h Y _ _ _ q
    refine Exists.elim (one_complement Y q) (fun Z hZ => ?_)
    exact Exists.intro Z (And.intro hZ.1 (fun v => (hZ.2 v.val).mpr (h Y q v.property)))
  next =>
    intro h Y _ _ _ q v hv
    refine Exists.elim (h Y q) (fun Z hZ => ?_)
    exact algebraic_of_closed_support Y q v (Exists.intro Z (And.intro hZ.1
      ((patch_zero_iff_supported Y q Z v).mp (hZ.2 (Subtype.mk v hv)))))

/-- Rank on the chosen subspace in the actual cohomology of the complement. -/
def restrictionRank (S : Submodule Rat (AmbientClass X (2*p))) (Z : Closeds X.left) : Nat :=
  Module.finrank Rat (LinearMap.range ((patchLinear X (outside X Z) (2*p)).comp S.subtype))

private theorem rank_intersection {V W : Type} [AddCommGroup V] [Module Rat V]
    [AddCommGroup W] [Module Rat W] [Module.Finite Rat V]
    (F : LinearMap (RingHom.id Rat) V W) (S : Submodule Rat V) :
    Module.finrank Rat (LinearMap.range (F.comp S.subtype)) +
      Module.finrank Rat (show Submodule Rat V from Min.min S (LinearMap.ker F)) = Module.finrank Rat S := by
  have h := LinearMap.finrank_range_add_finrank_ker (F.comp S.subtype)
  rw [LinearMap.ker_comp, <- Submodule.finrank_map_subtype_eq S,
    Submodule.map_comap_subtype] at h
  exact h

set_option maxRecDepth 3600 in
private theorem patch_ker_le (Z : Closeds X.left) (hZ : codimAtLeast X p Z) :
    LinearMap.ker (patchLinear X (outside X Z) (2*p)) <= algebraicCycleClassSpan X p := by
  intro v hv
  rw [LinearMap.mem_ker, patchLinear_apply] at hv
  exact algebraic_of_closed_support X p v (Exists.intro Z (And.intro hZ
    ((patch_zero_iff_supported X p Z v).mp hv)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3600 in
/-- The same open realizes the minimum for every subspace. The formula
requires no reverse inclusion from cycle classes to Hodge classes. -/
theorem minimum_restriction_rank :
    Exists fun Z : Closeds X.left => codimAtLeast X p Z /\
      LinearMap.ker (patchLinear X (outside X Z) (2*p)) = algebraicCycleClassSpan X p /\
      forall S : Submodule Rat (AmbientClass X (2*p)),
        restrictionRank X p S Z +
          Module.finrank Rat (show Submodule Rat (AmbientClass X (2*p)) from
            Min.min S (algebraicCycleClassSpan X p)) = Module.finrank Rat S /\
        forall W, codimAtLeast X p W -> restrictionRank X p S Z <= restrictionRank X p S W := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  have fv : Module.Finite Rat (AmbientClass X (2*p)) :=
    Module.Finite.of_injective (rationalPeriod X p) (periodEquiv X (2*p)).injective
  refine Exists.elim (one_complement X p) (fun Z hZ => ?_)
  have ker : LinearMap.ker (patchLinear X (outside X Z) (2*p)) = algebraicCycleClassSpan X p := by
    apply Submodule.ext
    intro v
    rw [LinearMap.mem_ker, patchLinear_apply]
    exact hZ.2 v
  refine Exists.intro Z (And.intro hZ.1 (And.intro ker ?_))
  intro S
  have hz := rank_intersection (patchLinear X (outside X Z) (2*p)) S
  rw [ker] at hz
  refine And.intro hz ?_
  intro W hw
  have eq := rank_intersection (patchLinear X (outside X W) (2*p)) S
  have le := Submodule.finrank_mono (inf_le_inf_left S (patch_ker_le X p W hw))
  unfold restrictionRank
  rw [<- eq] at hz
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left le
    (Module.finrank Rat (LinearMap.range ((patchLinear X (outside X Z) (2*p)).comp
      S.subtype)))).trans hz.le)

set_option maxHeartbeats 1100000 in
/-- A single rank-zero target in each degree on each variety. -/
theorem hodge_iff_zero_rank :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), Exists fun Z : Closeds Y.left => codimAtLeast Y q Z /\
          restrictionRank Y q (hodgeClasses Rat Y q) Z = 0 := by
  constructor
  next =>
    intro h Y _ _ _ q
    refine Exists.elim (minimum_restriction_rank Y q) (fun Z hz => ?_)
    refine Exists.intro Z (And.intro hz.1 ?_)
    have eq := (hz.2.2 (hodgeClasses Rat Y q)).1
    have le : hodgeClasses Rat Y q <= algebraicCycleClassSpan Y q := h Y q
    rw [show Min.min (hodgeClasses Rat Y q) (algebraicCycleClassSpan Y q) =
      hodgeClasses Rat Y q from inf_eq_left.mpr le] at eq
    exact Nat.add_right_cancel (eq.trans (Nat.zero_add _).symm)
  next =>
    intro h Y _ _ _ q
    have dim : Module.Finite Rat (PeriodDomain Y q) := period_homology_finite Y (2*q)
    have fv : Module.Finite Rat (AmbientClass Y (2*q)) :=
      Module.Finite.of_injective (rationalPeriod Y q) (periodEquiv Y (2*q)).injective
    refine Exists.elim (h Y q) (fun W hw => ?_)
    refine Exists.elim (minimum_restriction_rank Y q) (fun Z hz => ?_)
    let H := hodgeClasses Rat Y q
    let C := algebraicCycleClassSpan Y q
    have m := hz.2.2 H
    have zero : restrictionRank Y q H Z = 0 := Nat.eq_zero_of_le_zero
      ((m.2 W hw.1).trans hw.2.le)
    have eq := m.1
    rw [zero, Nat.zero_add] at eq
    have same : Min.min H C = H := Submodule.eq_of_le_of_finrank_le inf_le_left eq.ge
    exact (show H <= C from same.ge.trans inf_le_right)

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1900000 in
/-- A failure supplies a single unit pairing which survives on every
admissible complement. Only the representative on the open varies.
The same pair rules out a contraction gain for every allowed reinsertion. -/
theorem not_hodge_persistent (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun q : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      forall T : Submodule Rat (hodgeClasses Rat Y q),
      Exists fun b : PeriodDomain Y q =>
      Exists fun v : hodgeClasses Rat Y q =>
        rationalPeriod Y q v.val b = 1 /\
        bettiBound (hodgeClasses Rat Y q) (algebraicCycleClassSpan Y q)
          (rationalPeriod Y q) T b v /\
        (forall Z, codimAtLeast Y q Z ->
          Exists fun d : Homology Rat (TopCat.of (outside Y Z)) (2*q) =>
            openHomologyMap (Y := TopCat.of (ComplexPoint Y)) (2*q)
              (show outside Y Z <= Top.top from le_top) d = b /\
            cohomologyEquivDualHomology Rat (TopCat.of (outside Y Z)) (2*q)
              (ambientOnPatch Y (outside Y Z) (2*q) v.val) d = 1) /\
        forall K : Submodule Rat (PeriodDomain Y q), (Membership.mem K b \/
          (forall k : K, rationalPeriod Y q v.val k.val = 0)) ->
          Not (contractionGap (algebraicCycleClassSpan Y q) (rationalPeriod Y q) K b v.val) := by
  refine Exists.elim (not_hodge_forces_betti failure) (fun Y hY => ?_)
  refine Exists.elim hY (fun integral hi => ?_)
  refine Exists.elim hi (fun smooth hs => ?_)
  refine Exists.elim hs (fun projective hp => ?_)
  refine Exists.elim hp (fun q hw => ?_)
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q ?_))))
  intro T
  refine Exists.elim (hw T) (fun b hb => Exists.elim hb (fun v hv => ?_))
  have lift : liftsEverywhere Y q b := fun x hx =>
    (componentPeriod_zero_iff Y q x hx b).mp (hv.2.1 x hx)
  refine Exists.intro b (Exists.intro v (And.intro hv.1 (And.intro hv.2.2
    (And.intro ?_ (no_gain_of_lifts Y q b lift v.val hv.1)))))
  intro Z hZ
  refine Exists.elim (avoidsClosed_of_lifts Y q b lift Z hZ)
    (fun _ h => Exists.elim h (fun d hd => ?_))
  refine Exists.intro d (And.intro hd ?_)
  exact (patch_global Y (2*q) v.val (outside Y Z) d).trans
    ((congrArg (periodEquiv Y (2*q) v.val) hd).trans hv.1)

end
end LegendreTensor.Hodge
