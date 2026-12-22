/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TubeTransition

/-!
# Keeping the base in a scalar measurement of an overlap
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable {Y : TopCat.{0}} (U V : Opens Y) (t : ContinuousMap V Complex)
    (w : ContinuousMap V Real) (move : ContinuousMap (Prod V Complex) V) (r : Real)

/-- The zero set of w marks the stratum. Any point off it may be
moved freely. On the stratum the outer part already lies in U. -/
def diskCollar : Prop :=
  0 < r /\ (forall y, move (y,t y) = y) /\
    (forall y : V, Membership.mem U y.val -> w y = 0 -> r < Norm.norm (t y)) /\
    (forall (y : V) (z : Complex), w y = 0 -> t (move (y,z)) = z /\ w (move (y,z)) = 0) /\
    forall (y : V) (z : Complex), (w y = 0 -> r < Norm.norm z) ->
      Membership.mem U (move (y,z)).val

variable (h : ContinuousMap V Complex)

private def lineValue (s : unitInterval) (y : V) := t y + HSMul.hSMul s.val (h y - t y)

private def gauge (y : V) (v : Complex) := Max.max (Norm.norm (w y)) (Norm.norm v)

private def returnValue (s : unitInterval) (y : V) :=
  let a := (1-s.val) * gauge V w y (t y) + s.val * (r+1)
  let v := lineValue V t h s y
  HSMul.hSMul (a / gauge V w y v) v

variable (collar : diskCollar U V t w move r)
    (near : forall y : V, Membership.mem U y.val -> w y = 0 ->
      Norm.norm (h y - t y) < Norm.norm (t y))

private theorem gauge_pos (y : V) (v : Complex) (nz : w y = 0 -> Not (v = 0)) :
    0 < gauge V w y v := by
  by_cases hw : w y = 0
  next => exact (norm_pos_iff.mpr (nz hw)).trans_le (le_max_right _ _)
  next => exact (norm_pos_iff.mpr hw).trans_le (le_max_left _ _)

include near in
private theorem line_nonzero (s : unitInterval) (y : V) (hy : Membership.mem U y.val)
    (hw : w y = 0) : Not (lineValue V t h s y = 0) := by
  intro eq
  have bad : HSMul.hSMul s.val (h y - t y) = -t y := eq_neg_of_add_eq_zero_right eq
  have le : Norm.norm (HSMul.hSMul s.val (h y - t y)) <= Norm.norm (h y - t y) := by
    rw [norm_smul, Real.norm_of_nonneg s.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.property.2
  rw [bad, norm_neg] at le
  exact (not_lt_of_ge le) (near y hy hw)

local macro "circleCancel" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

private theorem radial_norm (a : Real) (pos : 0 < a) (y : V) (hw : w y = 0)
    (v : Complex) (nz : Not (v = 0)) :
    Norm.norm (HSMul.hSMul (a / gauge V w y v) v) = a := by
  rw [gauge, hw, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
    Real.norm_of_nonneg (div_nonneg pos.le (norm_nonneg _)),
    circleCancel _ (norm_ne_zero_iff.mpr nz)]

include collar near in
private theorem return_inside (s : unitInterval) (y : V) (hy : Membership.mem U y.val) :
    Membership.mem U (move (y,returnValue V t w r h s y)).val := by
  apply collar.2.2.2.2
  intro hw
  have a : r < gauge V w y (t y) :=
    (collar.2.2.1 y hy hw).trans_le (le_max_right _ _)
  have bound : r < (1-s.val) * gauge V w y (t y) + s.val * (r+1) := by
    have x := mul_le_mul_of_nonneg_left (min_le_left (gauge V w y (t y)) (r+1))
      (sub_nonneg.mpr s.property.2)
    have y1 := mul_le_mul_of_nonneg_left (min_le_right (gauge V w y (t y)) (r+1)) s.property.1
    have b := add_le_add x y1
    rw [<- add_mul, sub_add_cancel, one_mul] at b
    exact (lt_min a (lt_add_one r)).trans_le b
  unfold returnValue
  rw [radial_norm V w _ (collar.1.trans bound) y hw _
    (line_nonzero U V t w h near s y hy hw)]
  exact bound

private def endValue (y : V) :=
  HSMul.hSMul ((r+1) / gauge V w y (h y)) (h y)

include collar in
private theorem end_inside (y : V) (nz : w y = 0 -> Not (h y = 0)) :
    Membership.mem U (move (y,endValue V w r h y)).val := by
  apply collar.2.2.2.2
  intro hw
  unfold endValue
  rw [radial_norm V w _ (collar.1.trans (lt_add_one r)) y hw _ (nz hw)]
  exact lt_add_one r

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3800 in
include collar near in
/-- An endomorphism of the overlap, homotopic to its identity,
that extends over the second patch with the marked zeros deleted. -/
theorem collar_extension (D : Opens Y) (dv : D <= V)
    (safe : forall y : V, Membership.mem D y.val -> w y = 0 -> Not (h y = 0)) :
    let T := (Opens.toTopCat Y).obj (Min.min V U)
    Exists fun f : Quiver.Hom T T =>
    Exists fun g : Quiver.Hom ((Opens.toTopCat Y).obj D) T =>
      Nonempty (TopCat.Homotopy (CategoryStruct.id T) f) /\
      CategoryStruct.comp ((Opens.toTopCat Y).map
        (homOfLE (show Min.min D U <= Min.min V U from inf_le_inf dv le_rfl))) f =
      CategoryStruct.comp ((Opens.toTopCat Y).map
        (homOfLE (show Min.min D U <= D from inf_le_left))) g := by
  let T := (Opens.toTopCat Y).obj (Min.min V U)
  let i : T -> V := fun z => Subtype.mk z.val z.property.1
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let j : D -> V := fun z => Subtype.mk z.val (dv z.property)
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  let K := Prod unitInterval T
  let b : K -> V := fun z => i z.2
  have cb : Continuous b := ci.comp continuous_snd
  have cs : Continuous (fun z : K => z.1.val) := continuous_subtype_val.comp continuous_fst
  have cl : Continuous (fun z : K => lineValue V t h z.1 (b z)) :=
    (t.continuous.comp cb).add (cs.smul ((h.continuous.comp cb).sub (t.continuous.comp cb)))
  have cr : Continuous (fun z : K => returnValue V t w r h z.1 (b z)) := by
    have c := (w.continuous.comp cb).norm
    have base := c.max (t.continuous.comp cb).norm
    exact ((((continuous_const.sub cs).mul base).add (cs.mul continuous_const)).div
      (c.max cl.norm) (fun z => (gauge_pos V w (b z) _
        (line_nonzero U V t w h near z.1 _ z.2.property.2)).ne')).smul cl
  let F : K -> T := fun z => Subtype.mk (move (b z,returnValue V t w r h z.1 (b z))).val
    (And.intro (Subtype.property _) (return_inside U V t w move r h collar near z.1 _
      z.2.property.2))
  have cf : Continuous F :=
    (continuous_subtype_val.comp (move.continuous.comp (cb.prodMk cr))).subtype_mk _
  let f : Quiver.Hom T T := TopCat.ofHom (ContinuousMap.mk (fun z => F (1,z))
    (cf.comp (continuous_const.prodMk continuous_id)))
  let G : D -> T := fun z => Subtype.mk (move (j z,endValue V w r h (j z))).val
    (And.intro (Subtype.property _) (end_inside U V t w move r h collar (j z)
      (safe _ z.property)))
  have ce : Continuous (fun z : D => endValue V w r h (j z)) :=
    (continuous_const.div (((w.continuous.comp cj).norm).max (h.continuous.comp cj).norm)
      (fun z => (gauge_pos V w _ _ (safe (j z) z.property)).ne')).smul (h.continuous.comp cj)
  have cg : Continuous G :=
    (continuous_subtype_val.comp (move.continuous.comp (cj.prodMk ce))).subtype_mk _
  refine Exists.intro f (Exists.intro (TopCat.ofHom (ContinuousMap.mk G cg)) (And.intro ?_ ?_))
  next =>
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk F cf) ?_ (fun _ => rfl))
    intro y
    have nz := gauge_pos V w (i y) (t (i y)) (fun hw => norm_pos_iff.mp
      (collar.1.trans (collar.2.2.1 _ y.property.2 hw)))
    have eq : returnValue V t w r h 0 (i y) = t (i y) := by
      simp [returnValue, lineValue, nz.ne']
    apply Subtype.ext
    change (move (i y,returnValue V t w r h 0 (i y))).val = y.val
    rw [eq, collar.2.1]
  next =>
    apply TopCat.ext
    intro y
    let a : V := Subtype.mk y.val (dv y.property.1)
    have eq : returnValue V t w r h 1 a = endValue V w r h a := by
      simp [returnValue, lineValue, endValue, add_comm (t a) (h a - t a)]
    apply Subtype.ext
    change (move (a,returnValue V t w r h 1 a)).val = (move (a,endValue V w r h a)).val
    rw [eq]

end
end LegendreTensor.Hodge
