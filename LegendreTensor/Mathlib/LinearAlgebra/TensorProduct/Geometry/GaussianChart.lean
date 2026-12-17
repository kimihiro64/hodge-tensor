/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.AffineChart
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian mean width on convex Euclidean charts

A shared binary label costs the expected support in a standard
Gaussian direction times the square root of twice pi. The projection
law, its normalization on every segment and its reflection symmetry
are proved here for the standard Gaussian.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open MeasureTheory ProbabilityTheory ProjectionOverlap

universe u v w

private theorem half_line :
    integral (volume.restrict (Set.Ioi (0 : Real)))
      (fun x => x * Real.exp (-(1/2) * x ^ 2)) = 1 := by
  apply Complex.ofReal_injective
  have hb : 0 < (Complex.ofReal (1/2)).re := by
    rw [Complex.ofReal_re]
    exact div_pos zero_lt_one zero_lt_two
  rw [<- integral_complex_ofReal, Complex.ofReal_one]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [integral_mul_cexp_neg_mul_sq hb]
  have h : (2 : Complex) * Complex.ofReal (1/2) = 1 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [h, inv_one]

/-- Calibration of the positive part, including the Gaussian
    density factor rather than the absolute first moment. -/
theorem gaussian_positive_part :
    Real.sqrt (2 * Real.pi) * integral (gaussianReal 0 1) (fun x => max 0 x) = 1 := by
  let r := Real.sqrt (2 * Real.pi)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  let h := fun x : Real => x * Real.exp (-(1/2) * x ^ 2)
  have eq : (fun x : Real => HSMul.hSMul (gaussianPDFReal 0 1 x) (max 0 x)) =
      (Set.Ioi 0).indicator (fun x => (1/r) * h x) := by
    funext x
    rw [smul_eq_mul]
    by_cases hx : 0 < x
    case pos =>
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), max_eq_right hx.le, gaussianPDFReal,
        NNReal.coe_one, mul_one, sub_zero, mul_one]
      have e : -(x ^ 2) / 2 = -(1/2) * x ^ 2 := by ring
      rw [e]
      unfold h r
      ring
    case neg =>
      rw [Set.indicator_of_notMem (show Not (Membership.mem (Set.Ioi 0) x) from hx),
        max_eq_left (le_of_not_gt hx), mul_zero]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, eq,
    integral_indicator measurableSet_Ioi, integral_const_mul]
  change r * (1/r * integral (volume.restrict (Set.Ioi 0)) h) = 1
  unfold h
  rw [half_line, mul_one, <- mul_div_assoc, mul_one, div_self hr.ne']

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] [MeasurableSpace E] [BorelSpace E]

/-- Equality of the projected distribution and a scaled standard
    real Gaussian. This includes the degenerate case v = 0. -/
theorem gaussian_projection (v : E) :
    (stdGaussian E).map (innerSL Real v) =
      (gaussianReal 0 1).map (fun x => Norm.norm v * x) := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, Real.toNNReal_of_nonneg (sq_nonneg _),
    gaussianReal_map_const_mul, mul_zero, mul_one]

/-- The actual standard Gaussian satisfies the segment equation
    in every finite dimension. -/
theorem gaussian_segment [DecidableEq E] (v : E) :
    width (stdGaussian E) (fun w => (innerSL Real w).toLinearMap)
      (Real.sqrt (2 * Real.pi)) (insert 0 {v}) = Norm.norm v := by
  let f := fun x : Real => max 0 x
  have hf : Measurable f := measurable_const.max measurable_id
  have e : (fun w => peak (insert 0 {v}) (innerSL Real w).toLinearMap) =
      fun w => f (innerSL Real v w) := by
    funext w
    rw [peak_pair]
    change max 0 (inner Real w v) = max 0 (inner Real v w)
    rw [real_inner_comm]
  have hs : Measurable (fun x : Real => Norm.norm v * x) := measurable_const.mul measurable_id
  rw [width, e, <- integral_map (innerSL Real v).continuous.aemeasurable
    hf.aestronglyMeasurable, gaussian_projection, integral_map hs.aemeasurable
      hf.aestronglyMeasurable]
  have scale (x : Real) : f (Norm.norm v * x) = Norm.norm v * f x := by
    unfold f
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
  simp only [scale, integral_const_mul]
  rw [mul_left_comm]
  unfold f
  rw [gaussian_positive_part, mul_one]

private theorem flip_standard (s : Finset E) (k : Real) :
    width (stdGaussian E) (fun w => -(innerSL Real w).toLinearMap) k s =
      width (stdGaussian E) (fun w => (innerSL Real w).toLinearMap) k s := by
  let e := LinearIsometryEquiv.neg Real (E := E)
  have map : (stdGaussian E).map e = stdGaussian E := stdGaussian_map e
  have embed : MeasurableEmbedding e := (MeasurableEquiv.neg E).measurableEmbedding
  have eq (w : E) : (innerSL Real (e w)).toLinearMap = -(innerSL Real w).toLinearMap := by
    change (innerSL Real (-w)).toLinearMap = _
    rw [map_neg]
    rfl
  have h : integral ((stdGaussian E).map e) (fun w => peak s (innerSL Real w).toLinearMap) =
      integral (stdGaussian E) (fun w => peak s (innerSL Real (e w)).toLinearMap) :=
    embed.integral_map (fun w => peak s (innerSL Real w).toLinearMap)
  rw [map] at h
  simp only [eq] at h
  exact congrArg (fun x => k*x) h.symm

/-- For every finite nonempty configuration in a convex Euclidean
    chart, the binary reader price is its normalized Gaussian mean
    width. The standard Gaussian is on the model space. -/
theorem IsSpectralSystem.reader_gaussian_chart
    {Z : Type u} [MetricSpace Z] [DecidableEq Z] {F : Type w} [Field F]
    (L : Type v) [Fintype L] [Nonempty L] {a : Subtype (@IsSiteSet Z) -> Real}
    {P : forall s : Subtype (@IsSiteSet Z), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (H : IsSpectralSystem a P) (size : Fintype.card L = 2)
    (g : E -> Z) {V : Set E} (hd : Convex Real V)
    (iso : forall x, V x -> forall y, V y -> dist (g x) (g y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (sub : Set.Subset (s : Set E) V) :
    readerCost a P L (s.image g) =
      Real.sqrt (2 * Real.pi) * integral (stdGaussian E)
        (fun w => s.sup' hs (fun x => inner Real w x)) := by
  classical
  rw [H.reader_convex_chart (stdGaussian E) (fun w => (innerSL Real w).toLinearMap) L size
    (Real.sqrt_nonneg _) gaussian_segment g hd iso hs sub, symmetricWidth, flip_standard,
    <- two_mul]
  have cancel (x : Real) : (2*x)/2 = x := by ring
  rw [cancel]
  simp only [width, peak, dite_eq_left hs]
  rfl

/-- A shared alphabet costs its logarithmic size in bits times the
    price for a binary alphabet on the same set of readers. -/
theorem IsSpectralSystem.reader_alphabet {Z : Type u} [MetricSpace Z]
    {F : Type w} [Field F] (J L : Type v) [Fintype J] [Nonempty J] [Fintype L] [Nonempty L]
    {a : Subtype (@IsSiteSet Z) -> Real}
    {P : forall s : Subtype (@IsSiteSet Z), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (H : IsSpectralSystem a P) (size : Fintype.card L = 2) (s : Finset Z) :
    readerCost a P J s = readerCost a P L s *
      (Real.log (Fintype.card J) / Real.log 2) := by
  classical
  by_cases ne : s.Nonempty
  case neg => rw [readerCost, readerCost, ite_eq_right ne, ite_eq_right ne, zero_mul]
  by_cases h : Nontrivial Z
  case neg =>
    rw [readerCost, readerCost, ite_eq_left ne, ite_eq_left ne,
      spaceValue_trivial h, spaceValue_trivial h, zero_mul]
  let : Nontrivial Z := h
  let : Nonempty s := ne.to_subtype
  have e := exists_site_cover (fun i : s => i.val)
  let d := e.choose
  let r := e.choose_spec.choose
  have val (i : s) : (r i).val = i.val := e.choose_spec.choose_spec i
  let i := Classical.arbitrary s
  have hi : Set.range r (r i) := Exists.intro i rfl
  let j := Classical.arbitrary J
  let l := Classical.arbitrary L
  rw [readerCost, readerCost, ite_eq_left ne, ite_eq_left ne, H.value_at _ _ d r val,
    H.value_at _ _ d r val, atSites_diagonal F r j, atSites_diagonal F r l,
    bitPrice_shared (P d) (H.2.1 d) _ _ _ hi (ULift.up.{u} j),
    bitPrice_shared (P d) (H.2.1 d) _ _ _ hi (ULift.up.{u} l), Fintype.card_ulift,
    Fintype.card_ulift, size, Nat.cast_ofNat, div_self (Real.log_pos one_lt_two).ne', mul_one]

/-- Gaussian chart price for an arbitrary nonempty finite alphabet.
    A singleton alphabet has zero cost. -/
theorem IsSpectralSystem.reader_gaussian_alphabet
    {Z : Type u} [MetricSpace Z] [DecidableEq Z] {F : Type w} [Field F]
    (J : Type v) [Fintype J] [Nonempty J] {a : Subtype (@IsSiteSet Z) -> Real}
    {P : forall s : Subtype (@IsSiteSet Z), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (H : IsSpectralSystem a P)
    (g : E -> Z) {V : Set E} (hd : Convex Real V)
    (iso : forall x, V x -> forall y, V y -> dist (g x) (g y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (sub : Set.Subset (s : Set E) V) :
    readerCost a P J (s.image g) =
      Real.sqrt (2 * Real.pi) * integral (stdGaussian E)
        (fun w => s.sup' hs (fun x => inner Real w x)) *
          (Real.log (Fintype.card J) / Real.log 2) := by
  have size : Fintype.card (ULift.{v} (Fin 2)) = 2 := by
    rw [Fintype.card_ulift, Fintype.card_fin]
  rw [H.reader_alphabet J _ size, H.reader_gaussian_chart _ size g hd iso hs sub]

end TensorGeometry.Classes

end
