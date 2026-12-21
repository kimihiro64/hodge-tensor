/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FlatMaps

/-!
# Pulling back supported classes along flat maps
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable {X Y : CycleBase} (f : Quiver.Hom X Y)

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

private theorem mapped_rank {A B C D : Type}
    [AddCommGroup A] [Module Rat A] [AddCommGroup B] [Module Rat B]
    [AddCommGroup C] [Module Rat C] [AddCommGroup D] [Module Rat D]
    [Module.Finite Rat A] (S : Submodule Rat A) (T : LinearMap (RingHom.id Rat) A B)
    (F : LinearMap (RingHom.id Rat) A C) (G : LinearMap (RingHom.id Rat) B D)
    (h : forall a, F a = 0 -> G (T a) = 0) :
    Module.finrank Rat (LinearMap.range (G.comp (S.map T).subtype)) <=
      Module.finrank Rat (LinearMap.range (F.comp S.subtype)) := by
  let L : LinearMap (RingHom.id Rat) S (S.map T) := T.restrict
    (fun x hx => Submodule.mem_map.mpr (Exists.intro x (And.intro hx rfl)))
  have top : LinearMap.range L = Top.top := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine Exists.elim (Submodule.mem_map.mp y.property) (fun x hx => ?_)
    exact Exists.intro (Subtype.mk x hx.1) (Subtype.ext hx.2)
  let J := (G.comp (S.map T).subtype).comp L
  have le : LinearMap.ker (F.comp S.subtype) <= LinearMap.ker J := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact h x.val (LinearMap.mem_ker.mp hx)
  have d := Submodule.finrank_mono le
  have e := LinearMap.finrank_range_add_finrank_ker J
  have k := LinearMap.finrank_range_add_finrank_ker (F.comp S.subtype)
  rw [<- LinearMap.range_comp_of_range_eq_top _ top]
  change Module.finrank Rat (LinearMap.range J) <= _
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3600 in
/-- Restriction rank cannot increase on passing to the inverse image
of a support. This inequality does not need flatness. -/
theorem inverseSupport_rank (p : Nat) (Z : Closeds Y.left)
    (S : Submodule Rat (AmbientClass Y (2*p))) :
    restrictionRank X p (S.map (periodPull f p)) (inverseSupport f Z) <=
      restrictionRank Y p S Z := by
  have dim : Module.Finite Rat (PeriodDomain Y p) := period_homology_finite Y (2*p)
  have fv : Module.Finite Rat (AmbientClass Y (2*p)) :=
    Module.Finite.of_injective (rationalPeriod Y p) (periodEquiv Y (2*p)).injective
  apply mapped_rank S (periodPull f p) (patchLinear Y (outside Y Z) (2*p))
    (patchLinear X (outside X (inverseSupport f Z)) (2*p))
  intro v hv
  rw [patchLinear_apply, patch_zero_iff_supported] at hv
  rw [patchLinear_apply, patch_zero_iff_supported]
  exact supported_periodPull f p Z v hv

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3600 in
/-- Compare both actual minima by the same map of varieties. The two
complements can be chosen before the test subspace is specified. -/
theorem flat_minima [Flat f.left] (p : Nat) :
    Exists fun A : Closeds X.left => Exists fun B : Closeds Y.left =>
      codimAtLeast X p A /\ codimAtLeast Y p B /\
      LinearMap.ker (patchLinear X (outside X A) (2*p)) = algebraicCycleClassSpan X p /\
      LinearMap.ker (patchLinear Y (outside Y B) (2*p)) = algebraicCycleClassSpan Y p /\
      forall S : Submodule Rat (AmbientClass Y (2*p)),
        restrictionRank X p (S.map (periodPull f p)) A <= restrictionRank Y p S B := by
  refine Exists.elim (minimum_restriction_rank X p) (fun A ha => ?_)
  refine Exists.elim (minimum_restriction_rank Y p) (fun B hb => ?_)
  refine Exists.intro A (Exists.intro B (And.intro ha.1 (And.intro hb.1
    (And.intro ha.2.1 (And.intro hb.2.1 ?_)))))
  intro S
  exact ((ha.2.2 (S.map (periodPull f p))).2 (inverseSupport f B)
    (inverseSupport_codim f p B hb.1)).trans (inverseSupport_rank f p B S)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3600 in
/-- One open on the source tests every proposed recovery through a
flat map. The target need only give the same restriction there. -/
theorem not_hodge_flat (failure : Not HodgeConjecture) :
    Exists fun U : CycleBase =>
    Exists fun integral : IsIntegral U.left =>
    Exists fun smooth : Smooth U.hom =>
    Exists fun projective : IsProjective U.hom =>
    Exists fun r : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      Exists fun Z : Closeds U.left => codimAtLeast U r Z /\
      Exists fun b : PeriodDomain U r =>
      Exists fun v : hodgeClasses Rat U r =>
        rationalPeriod U r v.val b = 1 /\
        forall (V : CycleBase) [IsIntegral V.left] [Smooth V.hom] [IsProjective V.hom]
            (g : Quiver.Hom U V) [Flat g.left] (w : AmbientClass V (2*r)),
          patchLinear U (outside U Z) (2*r) (periodPull g r w) =
            patchLinear U (outside U Z) (2*r) v.val ->
          let c := periodPush g r b
          rationalPeriod V r w c = 1 /\ avoidsClosed V r c /\
            forall K : Submodule Rat (PeriodDomain V r), (Membership.mem K c \/
              (forall k : K, rationalPeriod V r w k.val = 0)) ->
              Not (contractionGap (algebraicCycleClassSpan V r) (rationalPeriod V r) K c w) := by
  refine Exists.elim (not_hodge_forces_betti failure) (fun U hU => ?_)
  refine Exists.elim hU (fun integral hi => ?_)
  refine Exists.elim hi (fun smooth hs => ?_)
  refine Exists.elim hs (fun projective hp => ?_)
  refine Exists.elim hp (fun r hw => ?_)
  refine Exists.elim (one_complement U r) (fun Z hz => ?_)
  refine Exists.elim (hw Bot.bot) (fun b hb => Exists.elim hb (fun v hv => ?_))
  have lift : liftsEverywhere U r b := fun x hx =>
    (componentPeriod_zero_iff U r x hx b).mp (hv.2.1 x hx)
  refine Exists.intro U (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro r (Exists.intro Z (And.intro hz.1
      (Exists.intro b (Exists.intro v (And.intro hv.1 ?_)))))))))
  intro V _ _ _ g _ w eq
  have alg : Membership.mem (algebraicCycleClassSpan U r) (periodPull g r w - v.val) := by
    apply (hz.2 _).mp
    rw [<- patchLinear_apply, map_sub, sub_eq_zero]
    exact eq
  exact flat_no_gain g r b lift v.val hv.1 w alg

end
end LegendreTensor.Hodge
