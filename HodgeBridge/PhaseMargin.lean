/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PhaseSection
import StratumCut

/-!
# Turning a simultaneous phase margin into a scalar cut
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

private def gain (d : Real) (f : Complex) : Real := d / (Norm.norm f ^ 2 + 1)

private theorem gain_pos {d : Real} (hd : 0 < d) (f : Complex) : 0 < gain d f :=
  div_pos hd (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one)

local macro "gainCancel" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

private theorem gain_close {d : Real} (hd : 0 < d) (f t : Complex)
    (edge : d < (f * starRingEnd Complex t).re) :
    Norm.norm ((gain d f : Complex) * f - t) < Norm.norm t := by
  let b := gain d f
  have hb : 0 < b := gain_pos hd f
  have bound : b * Complex.normSq f < d := by
    rw [<- Complex.sq_norm]
    have eq : b * (Norm.norm f ^ 2 + 1) = d :=
      gainCancel _ (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hb).trans_eq eq
  have small : b * b * Complex.normSq f < 2 * (b * (f * starRingEnd Complex t).re) := by
    rw [mul_assoc b b, two_mul]
    have half := mul_lt_mul_of_pos_left (bound.trans edge) hb
    exact half.trans (lt_add_of_pos_right _ (mul_pos hb (hd.trans edge)))
  have sq : Norm.norm ((b : Complex) * f - t) ^ 2 < Norm.norm t ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, mul_assoc (b : Complex), Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sub_lt_iff_lt_add, add_comm (Complex.normSq t)]
    exact add_lt_add_left small _
  have norm := sq_lt_sq.mp sq
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at norm
  exact norm

variable (X : CycleBase) (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real) (r : Real)
    {n : Nat} (s : Fin n -> LocalSection X O)

set_option maxHeartbeats 1300000 in
include inside in
/-- The scalar multiplier can vary with the point. It is strictly
positive, so the sole zero set used by the cut is still algebraic.
The section evaluations need no global upper bound. -/
theorem phase_equation
    (sep : Not (Membership.mem (closure (convexHull Real (phaseSamples X O V t w r s))) 0)) :
    Exists fun f : LocalSection X O =>
    Exists fun q : ContinuousMap V Complex => circleFit V t w r q /\
      markedZero X V w q /\ forall y : V, q y = 0 <-> Point.evaluate O f y.val = 0 := by
  refine Exists.elim (common_phase X O V inside t w r s sep) fun f hf =>
    Exists.elim hf fun d hd => ?_
  let z := sectionTuple X O V 1 inside (fun _ => f)
  let a : V -> Complex := fun y => z y 0
  have ca : Continuous a := (continuous_apply 0).comp z.continuous
  have cb : Continuous (fun y => gain d (a y)) :=
    continuous_const.div ((ca.norm.pow 2).add continuous_const)
      (fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne')
  let q := ContinuousMap.mk (fun y => (gain d (a y) : Complex) * a y)
    ((Complex.continuous_ofReal.comp cb).mul ca)
  have same (y : V) : q y = 0 <-> Point.evaluate O f y.val = 0 := by
    change (gain d (a y) : Complex) * a y = 0 <-> a y = 0
    rw [mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr (gain_pos hd.1 (a y)).ne')]
  refine Exists.intro f (Exists.intro q (And.intro ?_ (And.intro ?_ same)))
  next =>
    intro y hw h
    exact (gain_close hd.1 (a y) (t y) (hd.2 y hw h)).trans_eq h
  next =>
    refine Exists.elim (section_levels X O V inside f 0) fun C hc => Exists.intro C ?_
    intro y _
    exact (hc y).trans (same y).symm

end
end LegendreTensor.Hodge
