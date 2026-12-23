/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import NaturalReadout

/-!
# Actual local images in the common ambient quotient
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (U : PatchOpen X)

def chargeImage (W : PatchOpen X) : Submodule Rat (chargeSpace X p U) :=
  LinearMap.range ((chargeMap X p U).comp
    (openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top)))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem charge_mono {W V : PatchOpen X} (le : W <= V) :
    chargeImage X p U W <= chargeImage X p U V := by
  let i : Max.max W U <= Max.max V U := sup_le_sup le le_rfl
  intro q hq
  refine Exists.elim hq fun d hd => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (congrArg (chargeMap X p U)
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm).trans hd

/-- All neighborhoods enter, including those meeting the old omission. -/
def localDirections (x : ComplexPoint X) : Submodule Rat (chargeSpace X p U) :=
  iInf (fun N : Subtype (fun W : PatchOpen X => Membership.mem W x) =>
    chargeImage X p U N.val)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem local_le (x : ComplexPoint X) (W : PatchOpen X) (hx : Membership.mem W x) :
    localDirections X p U x <= chargeImage X p U W :=
  iInf_le _ (Subtype.mk W hx)

set_option maxHeartbeats 1500000 in
/-- A single neighborhood works simultaneously for every vector
and every further shrinking around the same point. -/
theorem local_stable (x : ComplexPoint X) :
    Exists fun N : PatchOpen X => Membership.mem N x /\
      forall W : PatchOpen X, Membership.mem W x -> W <= N ->
        chargeImage X p U W = localDirections X p U x := by
  classical
  have fin := charge_finite X p U
  let r (W : PatchOpen X) := Module.finrank Rat (chargeImage X p U W)
  have choices : Exists fun n : Nat => Exists fun W : PatchOpen X =>
      Membership.mem W x /\ r W = n :=
    Exists.intro (r Top.top) (Exists.intro Top.top (And.intro trivial rfl))
  refine Exists.elim (Nat.find_spec choices) fun N hN =>
    Exists.intro N (And.intro hN.1 ?_)
  have eq : chargeImage X p U N <= localDirections X p U x := by
    unfold localDirections
    refine le_iInf fun W => ?_
    let D := Min.min N W.val
    have small : r N <= r D := by
      rw [hN.2]
      exact Nat.find_min' choices (Exists.intro D (And.intro (And.intro hN.1 W.property) rfl))
    have same : chargeImage X p U D = chargeImage X p U N :=
      Submodule.eq_of_le_of_finrank_le (charge_mono X p U inf_le_left) small
    exact same.ge.trans (charge_mono X p U inf_le_right)
  intro W hx le
  exact le_antisymm ((charge_mono X p U le).trans eq) (local_le X p U x W hx)

/-- Uniformity in a second center is by containment. -/
theorem nearby_directions (x : ComplexPoint X) :
    Exists fun N : PatchOpen X => Membership.mem N x /\
      forall y, Membership.mem N y -> localDirections X p U y <= localDirections X p U x := by
  refine Exists.elim (local_stable X p U x) fun N hN =>
    Exists.intro N (And.intro hN.1 ?_)
  intro y hy
  exact (local_le X p U y N hy).trans (hN.2 N hN.1 le_rfl).le

set_option maxHeartbeats 1800000 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- Compute the image with actual cycles on the overlap. The kernel
condition on the U side is equivalent to admitting a matched lift.
The other side is contractible. -/
theorem charge_image_iff (hp : 0 < p) (P : chargeReturn X p U) (ret : retractsCharges X p U P)
    (W : PatchOpen X) [ContractibleSpace W] (q : chargeSpace X p U) :
    Membership.mem (chargeImage X p U W) q <->
      Exists fun w : OpenGroup (2*p-1) (Min.min W U) =>
        openHomologyMap (2*p-1) (show Min.min W U <= W from inf_le_left) w = 0 /\
        openHomologyMap (2*p-1) (show Min.min W U <= U from inf_le_right) w = 0 /\
        chargeRead X p hp U P W w = q := by
  constructor
  next =>
    intro h
    refine Exists.elim h fun d hd => ?_
    let b := openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top) d
    refine Exists.elim (excise_link X p hp U W W le_rfl d b rfl) fun w hw =>
      Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
    have tag := hw.2.2
    refine Exists.elim tag fun a ha => ?_
    have value := (charge_matched X p hp U P W ret _ a ha.1).trans
      ((congrArg (chargeMap X p U) ha.2).trans hd)
    exact (charge_natural X p hp U P W W le_rfl w).symm.trans value
  next =>
    intro h
    refine Exists.elim h fun w hw => Exists.elim ((matched_iff p hp U W w).mpr hw.2.1)
      fun d hd => Exists.intro d ?_
    exact (charge_matched X p hp U P W ret w d hd).symm.trans hw.2.2

end
end LegendreTensor.Hodge
