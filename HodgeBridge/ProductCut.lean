/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BoundaryRatios

/-!
# Extending a boundary ratio with algebraic zeros
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) (O : X.left.Opens) (V : Opens (TopCat.of (ComplexPoint X)))
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real) (r : Real)
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

private def pad (y : V) : Real :=
  Norm.norm (w y) + Norm.norm (Norm.norm (t y) - r)

private theorem pad_cont : Continuous (pad X V t w r) :=
  w.continuous.norm.add (t.continuous.norm.sub continuous_const).norm

private theorem pad_zero (y : V) :
    pad X V t w r y = 0 <-> w y = 0 /\ Norm.norm (t y) = r := by
  rw [pad, add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _),
    norm_eq_zero, norm_eq_zero, sub_eq_zero]

private theorem regular_cont (s : LocalSection X O)
    (sub : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) :
    Continuous (fun y : V => Point.evaluate O s y.val) :=
  (continuous_apply 0).comp (sectionTuple X O V 1 sub (fun _ => s)).continuous

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4500 in
/-- A quotient on the rim needs no pole control elsewhere.
Extend it by f times conjugate g divided by a positive real function.
Its zeros coincide exactly with the zeros of the regular product. -/
theorem extend_ratio (h : ContinuousMap (rimEnds X V t w r) Complex)
    (mem : Membership.mem (rimRatios X O V t w r inside) h) :
    Exists fun s : LocalSection X O => Exists fun q : ContinuousMap V Complex =>
      markedZero X V w q /\
        (forall y : V, q y = 0 <-> Point.evaluate O s y.val = 0) /\
        forall y : markedRim X V t w r, q y.val = h (stoneCechUnit y) := by
  refine Exists.elim mem fun f hf => Exists.elim hf fun g hg => ?_
  let a := fun y : V => Point.evaluate O f y.val
  let b := fun y : V => Point.evaluate O g y.val
  let e := fun y => Norm.norm (b y) ^ 2 + pad X V t w r y
  have ca : Continuous a := regular_cont X O V f inside
  have cb : Continuous b := regular_cont X O V g inside
  have ce : Continuous e := (cb.norm.pow 2).add (pad_cont X V t w r)
  have nz (y : V) : Not ((e y : Complex) = 0) := by
    apply Complex.ofReal_ne_zero.mpr
    intro eq
    have hp : 0 <= pad X V t w r y := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have both := (add_eq_zero_iff_of_nonneg (sq_nonneg _) hp).mp eq
    let z : markedRim X V t w r := Subtype.mk y ((pad_zero X V t w r y).mp both.2)
    apply (hg z).1
    rw [rimEval_value]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp both.1)
  let q := ContinuousMap.mk (fun y => a y * star (b y) / (e y : Complex))
    ((ca.mul cb.star).div (Complex.continuous_ofReal.comp ce) nz)
  have same (y : V) : q y = 0 <-> Point.evaluate O (f*g) y.val = 0 := by
    change a y * star (b y) / (e y : Complex) = 0 <-> _
    rw [div_eq_zero_iff, or_iff_left (nz y), mul_eq_zero, star_eq_zero,
      <- rimEval_value X O V inside y (f*g), map_mul, mul_eq_zero, rimEval_value,
      rimEval_value]
  refine Exists.intro (f*g) (Exists.intro q (And.intro ?_ (And.intro same ?_)))
  next =>
    refine Exists.elim (section_levels X O V inside (f*g) 0) fun C hc => Exists.intro C ?_
    intro y _
    exact (hc y).trans (same y).symm
  next =>
    intro y
    have agree : a y.val = h (stoneCechUnit y) * b y.val := by
      have eq := (hg y).2
      rw [rimEval_value, rimEval_value] at eq
      exact eq
    change a y.val * star (b y.val) / (e y.val : Complex) = _
    apply (div_eq_iff (nz y.val)).mpr
    rw [agree, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold e
    rw [(pad_zero X V t w r y.val).mpr y.property, add_zero]

end
end LegendreTensor.Hodge
