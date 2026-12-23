/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import QuietFamily

/-!
# One finite rational target for a fixed quiet open
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (U : PatchOpen X)

abbrev ambientPair := nestedPair (show U <= Top.top from le_top)

def intoRelative : LinearMap (RingHom.id Rat) (PeriodDomain X p)
    (RelativeHomology Rat (ambientPair X U) (2*p)) :=
  (relativeHomologyProjection Rat (ambientPair X U) (2*p)).hom

/-- The same target for all points, including points on different
charts. Only the open U enters its definition. -/
abbrev chargeSpace := LinearMap.range (intoRelative X p U)

abbrev chargeMap := (intoRelative X p U).rangeRestrict

theorem charge_finite : FiniteDimensional Rat (chargeSpace X p U) := by
  have fin : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  unfold chargeSpace
  infer_instance

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem charge_kernel :
    LinearMap.ker (chargeMap X p U) =
      LinearMap.range (openHomologyMap (2*p) (show U <= Top.top from le_top)) := by
  ext b
  rw [LinearMap.mem_ker]
  constructor
  next =>
    intro h
    exact (relativeProjection_eq_zero_iff (ambientPair X U) (2*p) b).mp
      (congrArg Subtype.val h)
  next =>
    intro h
    exact Subtype.ext ((relativeProjection_eq_zero_iff (ambientPair X U) (2*p) b).mpr h)

abbrev chargeReturn :=
  LinearMap (RingHom.id Rat) (RelativeHomology Rat (ambientPair X U) (2*p)) (chargeSpace X p U)

def retractsCharges (P : chargeReturn X p U) : Prop :=
  forall b, P (intoRelative X p U b) = chargeMap X p U b

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem charge_return : Exists fun P => retractsCharges X p U P := by
  let Q := chargeSpace X p U
  let f : LinearMap (RingHom.id Rat) Q Q := LinearMap.id
  refine Exists.elim (LinearMap.exists_extend f) fun P hP => Exists.intro P ?_
  intro b
  exact DFunLike.congr_fun hP (chargeMap X p U b)

def readsCharges (l : Module.Dual Rat (chargeSpace X p U)) : Prop :=
  forall b, l (chargeMap X p U b) = rationalPeriod X p v b

set_option maxHeartbeats 1400000 in
/-- The quiet condition is used only on the kernel of the ambient
projection. The resulting period functional precedes all charts. -/
theorem charge_period (quiet : quietOn X p v U) :
    Exists fun l => readsCharges X p v U l := by
  let q := chargeMap X p U
  let r := rationalPeriod X p v
  have mem : Membership.mem (LinearMap.range q.dualMap) r := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro b hb
    have h : Membership.mem (LinearMap.ker (chargeMap X p U)) b := hb
    rw [charge_kernel] at h
    refine Exists.elim h fun d hd => ?_
    rw [<- hd]
    exact quiet d
  refine Exists.elim mem fun f hf => Exists.intro f ?_
  exact fun b => DFunLike.congr_fun hf b

end
end LegendreTensor.Hodge
