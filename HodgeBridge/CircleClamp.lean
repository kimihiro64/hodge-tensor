/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ScalarCollar

/-!
# Circle comparison and extension over the punctured patch
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable {Y : TopCat.{0}} (U V : Opens Y) (t : ContinuousMap V Complex)
    (w : ContinuousMap V Real) (move : ContinuousMap (Prod V Complex) V) (r : Real)
    (q : ContinuousMap V Complex)

local macro "clampCancel" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

private def clampAt (r : Real) (x : Complex) : Complex :=
  HSMul.hSMul (r / Max.max r (Norm.norm x)) x

private theorem clamp_inner (hr : 0 < r) (x : Complex) (hx : Norm.norm x <= r) :
    clampAt r x = x := by
  rw [clampAt, max_eq_left hx, div_self hr.ne', one_smul]

private theorem clamp_outer (hr : 0 < r) (x : Complex) (hx : r < Norm.norm x) :
    Norm.norm (clampAt r x) = r /\ Norm.norm (clampAt r x - x) = Norm.norm x - r := by
  have pos := hr.trans hx
  have le : r / Norm.norm x <= 1 := (div_le_one pos).mpr hx.le
  rw [clampAt, max_eq_right hx.le]
  constructor
  next =>
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le pos.le), clampCancel _ pos.ne']
  next =>
    have eq : HSMul.hSMul (r / Norm.norm x) x - x =
        HSMul.hSMul (r / Norm.norm x - 1) x := by rw [sub_smul, one_smul]
    rw [eq, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr le), neg_sub,
      sub_mul, one_mul, clampCancel _ pos.ne']

/-- Only the values on the marked circles are compared. No bound
is required on the rest of the overlap or on the interior. -/
def circleFit : Prop :=
  forall y : V, w y = 0 -> Norm.norm (t y) = r -> Norm.norm (q y - t y) < r

variable (collar : diskCollar U V t w move r) (fit : circleFit V t w r q)

include collar fit in
private theorem clamp_compare (y : V) (hw : w y = 0) (large : r < Norm.norm (t y)) :
    Norm.norm (q (move (y,clampAt r (t y))) - t y) < Norm.norm (t y) := by
  let x := clampAt r (t y)
  let v := move (y,x)
  have atx : t v = x /\ w v = 0 := collar.2.2.2.1 y x hw
  have calcx := clamp_outer r collar.1 (t y) large
  have near : Norm.norm (q v - x) < r := by
    have h := fit v atx.2 (by rw [atx.1]; exact calcx.1)
    rw [atx.1] at h
    exact h
  refine (show Norm.norm (q v - t y) <= Norm.norm (q v - x) + Norm.norm (x - t y) from
    by simpa only [sub_add_sub_cancel] using norm_add_le (q v - x) (x - t y)).trans_lt ?_
  calc
    _ < r + (Norm.norm (t y) - r) := add_lt_add_of_lt_of_le near calcx.2.le
    _ = Norm.norm (t y) := by rw [add_comm, sub_add_cancel]

set_option maxRecDepth 4300 in
set_option maxHeartbeats 1300000 in
include collar fit in
/-- Retain the base as well as the scalar. This acts on the original
degree 2p-1, including degrees above the dimension of a circle. -/
theorem circle_zero (p : Nat) (hp : 0 < p)
    (D W : Opens Y) (dv : D <= V) (reach : W <= Max.max D U)
    (safe : forall y : V, Membership.mem D y.val -> w y = 0 -> Not (q y = 0))
    (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V U))) (quiet : transitionOnly p U V F)
    (d : OpenGroup (2*p) W) :
    F (openHomologyMap (2*p) (reach.trans (sup_le_sup dv le_rfl)) d) = 0 := by
  have c : Continuous (fun y => clampAt r (t y)) :=
    (continuous_const.div (continuous_const.max t.continuous.norm)
      (fun _ => (collar.1.trans_le (le_max_left _ _)).ne')).smul t.continuous
  let h : ContinuousMap V Complex := q.comp (move.comp
    (ContinuousMap.mk _ (continuous_id.prodMk c)))
  have outer (y : V) (hw : w y = 0) (big : r < Norm.norm (t y)) :
      Norm.norm (h y - t y) < Norm.norm (t y) :=
    clamp_compare U V t w move r q collar fit y hw big
  have near (y : V) (hy : Membership.mem U y.val) (hw : w y = 0) :
      Norm.norm (h y - t y) < Norm.norm (t y) :=
    outer y hw (collar.2.2.1 y hy hw)
  have good (y : V) (hy : Membership.mem D y.val) (hw : w y = 0) : Not (h y = 0) := by
    by_cases small : Norm.norm (t y) <= r
    next =>
      change Not (q (move (y,clampAt r (t y))) = 0)
      rw [clamp_inner r collar.1 _ small, collar.2.1]
      exact safe y hy hw
    next =>
      have bound := outer y hw (lt_of_not_ge small)
      intro zero
      rw [zero, zero_sub, norm_neg] at bound
      exact (lt_irrefl _) bound
  refine Exists.elim (collar_extension U V t w move r h collar near D dv good)
    fun f hf => Exists.elim hf fun g hg =>
    Exists.elim (simultaneous_match p hp U V D W dv reach d) fun b hb => ?_
  let T := (Opens.toTopCat Y).obj (Min.min V U)
  have eq : homologyMap Rat (2*p-1) (CategoryStruct.id T) = homologyMap Rat (2*p-1) f :=
    congrArg ModuleCat.Hom.hom
      (hg.1.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) (2*p-1))
  rw [homologyMap_id] at eq
  have zero : b = 0 := (DFunLike.congr_fun eq b).trans (hb.2 T f g hg.2)
  have mb := hb.1
  rw [zero] at mb
  exact transitionOnly.zero p hp U V F quiet _ mb

end
end LegendreTensor.Hodge
