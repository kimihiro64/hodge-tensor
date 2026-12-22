/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LinkRecovery
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Multiplication on a finite family of transition measurements
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))
    {m : Nat} (R : LinearMap (RingHom.id Rat) (OpenGroup (2*p-1) (Min.min V U))
      (Fin m -> Complex)) (L : Module.End Complex (Fin m -> Complex))

/-- Local control of a single coordinate on the measured transitions.
The patch may shrink with the tolerance. Only cycles dying on both
sides with a nonzero transition are tested. -/
def actsOnLinks (f : V -> Complex) : Prop :=
  forall y : V, Membership.mem (outside X A) y.val ->
    forall B : Real, 0 < B ->
      Exists fun W : Opens (TopCat.of (ComplexPoint X)) => Membership.mem W y.val /\
      W <= outside X A /\ Exists fun le : W <= V =>
      forall w : OpenGroup (2*p-1) (Min.min W U),
        openHomologyMap (2*p-1) (show Min.min W U <= W from inf_le_left) w = 0 ->
        openHomologyMap (2*p-1) (show Min.min W U <= U from inf_le_right) w = 0 ->
        let t := openHomologyMap (2*p-1) (inf_le_inf le (le_refl U)) w
        Not (linkDual X p (Min.min V U) a t = 0) ->
          B * Norm.norm (L (R t) - HSMul.hSMul (f y) (R t)) < Norm.norm (R t)

variable (maximal : maximalQuiet X p v A z U)
    (read : readsTransition X p v hp U V a) (f : V -> Complex)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4800 in
include maximal read in
/-- At each exceptional center an invertible shifted operator would
give a lower bound on the defect, contradicted by excision. -/
theorem transition_eigenvalue (act : actsOnLinks X p U V A a R L f)
    (y : V) (mem : Membership.mem (exceptionSet X A U) y.val) :
    L.HasEigenvalue (f y) := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  intro zero
  let H := L - HSMul.hSMul (f y) (1 : Module.End Complex (Fin m -> Complex))
  have inj : Function.Injective H := LinearMap.ker_eq_bot.mp zero
  let e := LinearEquiv.ofInjectiveEndo H inj
  let G := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  let B := Norm.norm G + 1
  have pos : 0 < B := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine Exists.elim (act y mem.1 B pos) fun W hw =>
    Exists.elim hw.2.2 fun le err =>
    Exists.elim (exception_charge X p v A z U maximal y.val mem W hw.1 hw.2.1)
      fun d hd => ?_
  let b := openHomologyMap (2*p) (show Max.max W U <= Top.top from le_top) d
  refine Exists.elim (excise_link X p hp U V W le d b rfl) fun w h => ?_
  let t := openHomologyMap (2*p-1) (inf_le_inf le (le_refl U)) w
  have nz : Not (linkDual X p (Min.min V U) a t = 0) := by
    rw [read_link X p v hp U V _ read b t h.2.2]
    exact hd
  have lt : B * Norm.norm (H (R t)) < Norm.norm (R t) := err w h.1 h.2.1 nz
  have inv : G (H (R t)) = R t := e.symm_apply_apply _
  have bound := G.le_opNorm (H (R t))
  rw [inv] at bound
  have leB : Norm.norm G <= B := le_add_of_nonneg_right zero_le_one
  exact (not_lt_of_ge (bound.trans (mul_le_mul_of_nonneg_right leB (norm_nonneg _)))) lt

set_option maxHeartbeats 1700000 in
include maximal read in
/-- At most m levels, counted before taking Zariski closures.
The matrix and the readings are independent of scale and center. -/
theorem transition_levels (act : actsOnLinks X p U V A a R L f) :
    Exists fun K : Finset Complex => K.card <= m /\
      forall y : V, Membership.mem (exceptionSet X A U) y.val -> Membership.mem K (f y) := by
  classical
  let P := LinearMap.charpoly L
  refine Exists.intro P.roots.toFinset (And.intro ?_ ?_)
  next =>
    refine le_trans (Multiset.toFinset_card_le P.roots) (le_trans (Polynomial.card_roots' P) ?_)
    rw [show P = LinearMap.charpoly L from rfl, LinearMap.charpoly_natDegree,
      Module.finrank_pi, Fintype.card_fin]
  next =>
    intro y hy
    have nz : Not (P = 0) := (LinearMap.charpoly_monic L).ne_zero
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly L (f y)).mp
        (transition_eigenvalue X p v hp U V A z a R L maximal read f act y hy)))

end
end LegendreTensor.Hodge
