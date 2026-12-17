/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.Analysis.RootSpan
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.AxisStretch

/-!
# Triangle density and the calibrated chart formula

Under the segment law the closed linear span of triangle supports
is the full space of continuous functions on the unit sphere. In
particular every finite configuration has arbitrarily accurate
finite triangle brackets. Neither a choice of projection law invariant
under reflection nor a common tangent system is needed.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open MeasureTheory ProjectionOverlap

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]

private def direction (z : E) : ContinuousMap (Metric.sphere (0 : E) 1) Real :=
  ContinuousMap.mk (fun x => inner Real x.val z)
    (continuous_subtype_val.inner continuous_const)

private theorem stretch_parameter {t : Real} (ht : 0 <= t) (a : Real) (ha : 0 <= a) :
    Exists fun c : Real => 2*c + c^2*a = t := by
  let r := Real.sqrt (1+t*a)
  let c := t / (1+r)
  have pos : 0 < 1+r := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have hr : r^2 = 1 + t*a := Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg ht ha))
  have hc : t = c * (1+r) := (div_eq_iff pos.ne').mp rfl
  have eq : c*a = r-1 := by
    unfold c
    rw [div_mul_eq_mul_div, div_eq_iff pos.ne']
    linarith only [hr]
  refine Exists.intro c ?_
  calc
    2*c + c^2*a = c * (2 + c*a) := by ring
    _ = t := by
      rw [eq]
      linarith only [hc]

private theorem direction_stretch {c t : Real} (z : E)
    (hc : 2 * c + c ^ 2 * Norm.norm z ^ 2 = t) (u : Metric.sphere (0 : E) 1) :
    ContinuousMap.rootCurve (ContinuousMap.positiveSquare (direction z)) t u =
      Norm.norm (axisStretch z c u.val) := by
  have hu := Metric.mem_sphere.mp u.property
  rw [dist_zero_right] at hu
  change Real.sqrt (1 + t * max 0 (inner Real u.val z) ^ 2) = _
  have eq : Norm.norm (axisStretch z c u.val) ^ 2 =
      1 + t * max 0 (inner Real u.val z) ^ 2 := by
    rw [axisStretch, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, hu, <- hc]
    rcases le_total 0 (inner Real u.val z) with h | h
    case inl =>
      rw [max_eq_right h]
      ring
    case inr =>
      rw [max_eq_left h]
      ring
  rw [<- eq, Real.sqrt_sq (norm_nonneg _)]

private theorem direction_separates (x y : Metric.sphere (0 : E) 1) (ne : Not (x = y)) :
    Not (direction (x.val-y.val) x = direction (x.val-y.val) y) := by
  intro eq
  change inner Real x.val (x.val-y.val) = inner Real y.val (x.val-y.val) at eq
  have nz : Not (x.val-y.val = 0) := sub_ne_zero.mpr (fun h => ne (Subtype.ext h))
  have h := real_inner_self_eq_norm_sq (x.val-y.val)
  rw [inner_sub_left, eq, sub_self] at h
  exact (pow_pos (norm_pos_iff.mpr nz) 2).ne h

variable [DecidableEq E] [FiniteDimensional Real E]
    {U : Type*} [MeasurableSpace U] (m : Measure U)
    (l : U -> LinearMap (RingHom.id Real) E Real) {k : Real}

/-- The calibrated segment equations suffice for uniform density
    on the full unit sphere, including the empty sphere. -/
theorem triangleSpan_dense
    (seg : forall x, width m l k (insert 0 {x}) = Norm.norm x)
    (f : ContinuousMap (Metric.sphere (0 : E) 1) Real) :
    Membership.mem (triangleSpan E).topologicalClosure f := by
  let D := Set.range (direction (E := E))
  have ne : D.Nonempty := Exists.intro _ (Exists.intro 0 rfl)
  refine ContinuousMap.mem_of_separating_roots
    (triangleSpan E).isClosed_topologicalClosure D ne ?_ ?_ ?_ f
  next =>
    intro a ha b hb t
    rw [<- ha.choose_spec, <- hb.choose_spec]
    refine Exists.intro (ha.choose + HSMul.hSMul t hb.choose) ?_
    apply ContinuousMap.ext
    intro u
    rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    change inner Real u.val (ha.choose + HSMul.hSMul t hb.choose) = _
    rw [inner_add_right, real_inner_smul_right]
    rfl
  next =>
    intro x y h
    exact Exists.intro _ (And.intro (Exists.intro _ rfl) (direction_separates x y h))
  next =>
    intro a ha
    refine Exists.intro (Set.Ioi 0) (And.intro (fun _ ht => ht) (And.intro ?_ ?_))
    next =>
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr le_rfl
    next =>
      intro t ht
      let z := ha.choose
      have hc := stretch_parameter (Set.mem_Ioi.mp ht).le _ (sq_nonneg (Norm.norm z))
      have h := axisStretch_norm_mem m l seg z hc.choose
      rw [<- ha.choose_spec]
      have eq := ContinuousMap.ext (f := ContinuousMap.rootCurve
          (ContinuousMap.positiveSquare (direction z)) t)
        (g := ContinuousMap.mk
          (fun u : Metric.sphere (0 : E) 1 => Norm.norm (axisStretch z hc.choose u.val))
          (((axisStretch_continuous z hc.choose).comp continuous_subtype_val).norm))
        (direction_stretch z hc.choose_spec)
      rw [eq]
      exact h

/-- Uniform approximation on the sphere supplies the two finite
    convex containments at arbitrarily small cost. -/
theorem triangleApprox_of_segments
    (seg : forall x, width m l k (insert 0 {x}) = Norm.norm x)
    {s : Finset E} (hs : s.Nonempty) : TriangleApprox s :=
  triangleApprox_of_mem_closure hs (triangleSpan_dense m l seg _)

variable {F : Type w} [Field F] (L : Type v) [Fintype L] [Nonempty L]

/-- The Euclidean price formula for any nonempty finite set and
    any family of real projections satisfying segment calibration. -/
theorem IsSpectralSystem.reader_flat_of_segments
    {a : Subtype (@IsSiteSet E) -> Real}
    {P : forall s : Subtype (@IsSiteSet E), RingHom (Classes.{u, max v u, w} s.val F) NNReal}
    (H : IsSpectralSystem a P) (size : Fintype.card L = 2) (hk : 0 <= k)
    (seg : forall x, width m l k (insert 0 {x}) = Norm.norm x)
    {s : Finset E} (hs : s.Nonempty) :
    readerCost a P L s = symmetricWidth m l k s :=
  H.reader_eq_symmetricWidth L m l size hk seg hs (triangleApprox_of_segments m l seg hs)

/-- Chart formula with a segment law in the model space.
    All triangle approximation and tangent inputs are discharged. -/
theorem IsSpectralSystem.reader_chart_of_segments {Z : Type u} [MetricSpace Z] [DecidableEq Z]
    {b : Subtype (@IsSiteSet Z) -> Real}
    {Q : forall t : Subtype (@IsSiteSet Z), RingHom (Classes.{u, max v u, w} t.val F) NNReal}
    (H : IsSpectralSystem b Q) (size : Fintype.card L = 2) (hk : 0 <= k)
    (seg : forall v, width m l k (insert 0 {v}) = Norm.norm v)
    (g : E -> Z) {V : Set E} (hd : Convex Real V) (zero : interior V 0)
    (iso : forall x, V x -> forall y, V y -> dist (g x) (g y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (sub : Set.Subset (s : Set E) V)
    (origin : convexHull Real (s : Set E) 0) :
    readerCost b Q L (s.image g) = symmetricWidth m l k s :=
  H.reader_chart_of_approx L m l size hk seg (fun _ ht => triangleApprox_of_segments m l seg ht)
    g hd zero iso hs sub origin

end TensorGeometry.Classes

end
