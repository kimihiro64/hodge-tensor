/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ProductDifference

/-!
# Linear cost of the two projected period families
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- The two inputs vary independently. The same homology class in
the same complement is used to evaluate both periods. -/
def jointPeriods (S : Submodule Rat (AmbientClass X (2*p)))
    (Z : Closeds (productSpace X X).left) :
    LinearMap (RingHom.id Rat) (Prod S S)
      (Module.Dual Rat (Homology Rat (productComplement X X Z) (2*p))) :=
  let L := (rationalPeriod X p).comp S.subtype
  let q := homologyMap Rat (2*p) (complementProjection X X Z X (firstProjection X X))
  let r := homologyMap Rat (2*p) (complementProjection X X Z X (secondProjection X X))
  (q.dualMap.comp L).coprod (r.dualMap.comp L)

theorem jointPeriods_apply (S : Submodule Rat (AmbientClass X (2*p)))
    (Z : Closeds (productSpace X X).left) (v : Prod S S)
    (c : Homology Rat (productComplement X X Z) (2*p)) :
    jointPeriods X p S Z v c =
      rationalPeriod X p v.1.val
        (homologyMap Rat (2*p) (complementProjection X X Z X (firstProjection X X)) c) +
      rationalPeriod X p v.2.val
        (homologyMap Rat (2*p) (complementProjection X X Z X (secondProjection X X)) c) := rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3800 in
private theorem joint_kernel_le (hp : 0 < p) (S : Submodule Rat (AmbientClass X (2*p)))
    (Z : Closeds (productSpace X X).left) (hz : codimAtLeast (productSpace X X) p Z) :
    let D := (algebraicCycleClassSpan X p).comap S.subtype
    LinearMap.ker (jointPeriods X p S Z) <= D.prod D := by
  intro D v hv
  have zero : liftsEverywhere X p 0 :=
    fun _ _ => Exists.intro 0 (map_zero _)
  have h (c : Homology Rat (productComplement X X Z) (2*p)) :
      jointPeriods X p S Z v c = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hv) c
  apply Submodule.mem_prod.mpr
  constructor
  next =>
    apply (algebraic_iff_lift_tests X p v.1.val).mpr
    intro b hb
    refine Exists.elim (joint_observer X p hp b 0 hb zero Z hz) (fun c hc => ?_)
    have e := h c
    rw [jointPeriods_apply, hc.1, hc.2, map_zero, add_zero] at e
    exact e
  next =>
    apply (algebraic_iff_lift_tests X p v.2.val).mpr
    intro b hb
    refine Exists.elim (joint_observer X p hp 0 b zero hb Z hz) (fun c hc => ?_)
    have e := h c
    rw [jointPeriods_apply, hc.1, hc.2, map_zero, zero_add] at e
    exact e

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 3800 in
/-- One support works for every subspace. The rank at this support is
twice the dimension left after quotienting by the algebraic part. -/
theorem minimum_joint_rank (hp : 0 < p) :
    Exists fun Z : Closeds (productSpace X X).left =>
      codimAtLeast (productSpace X X) p Z /\
      forall S : Submodule Rat (AmbientClass X (2*p)),
        Module.finrank Rat (LinearMap.range (jointPeriods X p S Z)) +
          2 * Module.finrank Rat (show Submodule Rat (AmbientClass X (2*p)) from
            Min.min S (algebraicCycleClassSpan X p)) = 2 * Module.finrank Rat S /\
        forall W, codimAtLeast (productSpace X X) p W ->
          LinearMap.ker (jointPeriods X p S W) <= LinearMap.ker (jointPeriods X p S Z) /\
          Module.finrank Rat (LinearMap.range (jointPeriods X p S Z)) <=
            Module.finrank Rat (LinearMap.range (jointPeriods X p S W)) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  have fv : Module.Finite Rat (AmbientClass X (2*p)) :=
    Module.Finite.of_injective (rationalPeriod X p) (periodEquiv X (2*p)).injective
  refine Exists.elim (least_joint_image X p hp) (fun Z hz => ?_)
  refine Exists.intro Z (And.intro hz.1 ?_)
  intro S
  let D := (algebraicCycleClassSpan X p).comap S.subtype
  have eq : LinearMap.ker (jointPeriods X p S Z) = D.prod D := by
    refine le_antisymm (joint_kernel_le X p hp S Z hz.1) ?_
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro c
    have h := (hz.2 _ _).mp (Exists.intro c (And.intro rfl rfl))
    have a := (algebraic_iff_lift_tests X p v.1.val).mp (Submodule.mem_prod.mp hv).1 _ h.1
    have b := (algebraic_iff_lift_tests X p v.2.val).mp (Submodule.mem_prod.mp hv).2 _ h.2
    rw [jointPeriods_apply, a, b, zero_add]
    rfl
  have rank := LinearMap.finrank_range_add_finrank_ker (jointPeriods X p S Z)
  constructor
  next =>
    rw [eq, (Submodule.prodEquiv D D).finrank_eq, Module.finrank_prod, Module.finrank_prod,
      <- Submodule.finrank_map_subtype_eq S D, Submodule.map_comap_subtype] at rank
    rw [two_mul (Module.finrank Rat (show Submodule Rat (AmbientClass X (2*p)) from
      Min.min S (algebraicCycleClassSpan X p))), two_mul (Module.finrank Rat S)]
    exact rank
  next =>
    intro W hw
    have le := (joint_kernel_le X p hp S W hw).trans eq.ge
    refine And.intro le ?_
    have mono := Submodule.finrank_mono le
    have other := LinearMap.finrank_range_add_finrank_ker (jointPeriods X p S W)
    omega

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4000 in
/-- Even a factorization through a single rational scalar, with
unrestricted rational coefficients, suffices for the full statement. -/
theorem hodge_iff_one_scalar :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), 0 < q ->
        Exists fun Z : Closeds (productSpace Y Y).left =>
          codimAtLeast (productSpace Y Y) q Z /\
          Exists fun encode : Module.Dual Rat (Prod (hodgeClasses Rat Y q) (hodgeClasses Rat Y q)) =>
          Exists fun decode : LinearMap (RingHom.id Rat) Rat
              (Module.Dual Rat (Homology Rat (productComplement Y Y Z) (2*q))) =>
            jointPeriods Y q (hodgeClasses Rat Y q) Z = decode.comp encode := by
  constructor
  next =>
    intro h Y _ _ _ q hq
    refine Exists.elim (least_joint_image Y q hq) (fun Z hz => ?_)
    refine Exists.intro Z (And.intro hz.1 (Exists.intro 0 (Exists.intro 0 ?_)))
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro c
    have obs := (hz.2 _ _).mp (Exists.intro c (And.intro rfl rfl))
    have a := (algebraic_iff_lift_tests Y q v.1.val).mp (h Y q v.1.property) _ obs.1
    have b := (algebraic_iff_lift_tests Y q v.2.val).mp (h Y q v.2.property) _ obs.2
    rw [jointPeriods_apply, a, b, zero_add]
    rfl
  next =>
    intro h Y _ _ _ q
    by_cases zero : q = 0
    next =>
      subst q
      intro v _
      apply (algebraic_iff_difference Y 0 v).mpr
      refine Exists.intro Top.top (And.intro (fun _ _ => ?_) ?_)
      next => rw [Nat.cast_zero]; exact bot_le
      next =>
        intro c
        have eq : complementProjection Y Y Top.top Y (firstProjection Y Y) =
            complementProjection Y Y Top.top Y (secondProjection Y Y) :=
          TopCat.ext (fun x => False.elim (x.property trivial))
        rw [eq]
    have hq := Nat.pos_of_ne_zero zero
    have dim : Module.Finite Rat (PeriodDomain Y q) := period_homology_finite Y (2*q)
    have fv : Module.Finite Rat (AmbientClass Y (2*q)) :=
      Module.Finite.of_injective (rationalPeriod Y q) (periodEquiv Y (2*q)).injective
    let H := hodgeClasses Rat Y q
    let C := algebraicCycleClassSpan Y q
    refine Exists.elim (h Y q hq) (fun W hw => ?_)
    refine Exists.elim hw.2 (fun encode he => Exists.elim he (fun decode eq => ?_))
    refine Exists.elim (minimum_joint_rank Y q hq) (fun Z hz => ?_)
    have small : Module.finrank Rat (LinearMap.range (jointPeriods Y q H W)) <= 1 := by
      have le : LinearMap.range (jointPeriods Y q H W) <= LinearMap.range decode := by
        rw [eq]
        intro y hy
        refine Exists.elim (LinearMap.mem_range.mp hy) (fun x hx => ?_)
        exact LinearMap.mem_range.mpr (Exists.intro (encode x) hx)
      exact (Submodule.finrank_mono le).trans ((LinearMap.finrank_range_le decode).trans
        (Module.finrank_self Rat).le)
    have low := ((hz.2 H).2 W hw.1).2.trans small
    have rank := (hz.2 H).1
    have full : Module.finrank Rat H <=
        Module.finrank Rat (show Submodule Rat (AmbientClass Y (2*q)) from Min.min H C) := by
      have bound (a b c : Nat) (h : a + 2*b = 2*c) (le : a <= 1) : c <= b := by omega
      exact bound _ _ _ rank low
    have same : Min.min H C = H := Submodule.eq_of_le_of_finrank_le inf_le_left full
    exact same.ge.trans inf_le_right

end
end LegendreTensor.Hodge
