/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocalDirections

/-!
# The same normalized ambient class at two centers
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (hp : 0 < p) (U : PatchOpen X)
    (A : Closeds X.left) (z : X.left)

set_option maxHeartbeats 1600000 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- Correct the representative by a class from U. This lifts the
actual ambient class, including its part forgotten by the quotient. -/
theorem lift_charge (W : PatchOpen X) (b : PeriodDomain X p)
    (hit : Membership.mem (chargeImage X p U W) (chargeMap X p U b)) :
    Exists fun d => openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top) d = b := by
  let j : U <= Max.max W U := le_sup_right
  let i : Max.max W U <= Top.top := le_top
  let F : LinearMap (RingHom.id Rat) (OpenGroup (2*p) (Max.max W U)) (PeriodDomain X p) :=
    openHomologyMap (2*p) i
  refine Exists.elim hit fun d hd => ?_
  have mem : Membership.mem (LinearMap.ker (chargeMap X p U)) (b - F d) := by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr hd.symm
  rw [charge_kernel] at mem
  refine Exists.elim mem fun e he => Exists.intro (openHomologyMap (2*p) j e + d) ?_
  have comp : F (openHomologyMap (2*p) j e) = b - F d :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) j i) e).symm.trans he
  exact (map_add F _ d).trans ((congrArg (fun t => t + F d) comp).trans (sub_add_cancel _ _))

set_option maxHeartbeats 1500000 in
theorem exceptional_unit (maximal : maximalQuiet X p v A z U) (y : ComplexPoint X)
    (mem : Membership.mem (exceptionSet X A U) y) :
    Exists fun b : PeriodDomain X p => rationalPeriod X p v b = 1 /\
      Membership.mem (localDirections X p U y) (chargeMap X p U b) := by
  refine Exists.elim (local_stable X p U y) fun N hN => ?_
  let W := Min.min N (outside X A)
  have hy : Membership.mem W y := And.intro hN.1 mem.1
  refine Exists.elim (exception_charge X p v A z U maximal y mem W hy inf_le_right)
    fun d hd => ?_
  let a : PeriodDomain X p := openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top) d
  let t := rationalPeriod X p v a
  have nz : Not (t = 0) := hd
  refine Exists.intro (HSMul.hSMul (Inv.inv t) a) (And.intro ?_ ?_)
  next =>
    rw [map_smul, smul_eq_mul]
    exact (mul_comm (Inv.inv t) t).trans
      ((div_eq_mul_inv t t).symm.trans (div_self nz))
  next =>
    rw [<- hN.2 W hy inf_le_left, map_smul]
    exact Submodule.smul_mem _ _ (Exists.intro d rfl)

variable (P : chargeReturn X p U) (V : PatchOpen X) [ContractibleSpace V]
    (a : linkClass X p (Min.min V U))

/-- The center may belong to the old omission. Both the actual
ambient class and the value read on the larger overlap are fixed. -/
def localizedAt (x : ComplexPoint X) (b : PeriodDomain X p) : Prop :=
  forall W : PatchOpen X, Membership.mem W x -> forall h : W <= V,
    Exists fun w : OpenGroup (2*p-1) (Min.min W U) =>
      openHomologyMap (2*p-1) (show Min.min W U <= W from inf_le_left) w = 0 /\
      openHomologyMap (2*p-1) (show Min.min W U <= U from inf_le_right) w = 0 /\
      let t := openHomologyMap (2*p-1) (inf_le_inf h (le_refl U)) w
      linkLift X p hp U V b t /\ chargeRead X p hp U P V t = chargeMap X p U b /\
        linkDual X p (Min.min V U) a t = 1

set_option maxHeartbeats 1600000 in
theorem localize_charge (ret : retractsCharges X p U P) (read : readsTransition X p v hp U V a)
    (x : ComplexPoint X) (b : PeriodDomain X p)
    (mem : Membership.mem (localDirections X p U x) (chargeMap X p U b))
    (unit : rationalPeriod X p v b = 1) :
    localizedAt X p hp U P V a x b := by
  intro W hx h
  refine Exists.elim (lift_charge X p U W b (local_le X p U x W hx mem)) fun d hd =>
    Exists.elim (excise_link X p hp U V W h d b hd) fun w hw =>
    Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro t
  refine And.intro hw.2.2 (And.intro ?_
    ((read_link X p v hp U V _ read b t hw.2.2).trans unit))
  refine Exists.elim hw.2.2 fun c hc => ?_
  exact (charge_matched X p hp U P V ret t c hc.1).trans
    (congrArg (chargeMap X p U) hc.2)

def pairedCharges (x : V) (y : V) : Prop :=
  Exists fun b : PeriodDomain X p => rationalPeriod X p v b = 1 /\
    localizedAt X p hp U P V a x.val b /\ localizedAt X p hp U P V a y.val b

set_option maxHeartbeats 1700000 in
/-- Choose one neighborhood before the second center. For every
exceptional y there, a single b works at x and y at all smaller scales. -/
theorem pair_near (maximal : maximalQuiet X p v A z U)
    (ret : retractsCharges X p U P) (read : readsTransition X p v hp U V a) (x : V) :
    Exists fun N : PatchOpen X => Membership.mem N x.val /\ N <= V /\
      forall y : V, Membership.mem N y.val -> Membership.mem (exceptionSet X A U) y.val ->
        pairedCharges X p v hp U P V a x y := by
  refine Exists.elim (nearby_directions X p U x.val) fun W hW =>
    Exists.intro (Min.min W V) (And.intro (And.intro hW.1 x.property)
      (And.intro inf_le_right ?_))
  intro y hy mem
  refine Exists.elim (exceptional_unit X p v U A z maximal y.val mem) fun b hb =>
    Exists.intro b (And.intro hb.1 (And.intro ?_ ?_))
  next => exact localize_charge X p v hp U P V a ret read x.val b (hW.2 _ hy.1 hb.2) hb.1
  next => exact localize_charge X p v hp U P V a ret read y.val b hb.2 hb.1

end
end LegendreTensor.Hodge
