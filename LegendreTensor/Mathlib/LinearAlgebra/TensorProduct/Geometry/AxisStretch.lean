/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleSupport
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# One-sided stretches from calibrated segment prices

After applying a linear form to a one-sided stretch, the positive
part is a triangle support or the difference of two segment supports
and a triangle support. Coordinate integrability suffices to integrate
this identity uniformly over the sphere. The resulting square-root
functions belong to the closed span of triangle supports.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open MeasureTheory ProjectionOverlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]

/-- Stretch only the component in the positive half of the chosen axis. -/
def axisStretch (z : E) (c : Real) (u : E) : E :=
  u + HSMul.hSMul (c * max 0 (inner Real u z)) z

theorem axisStretch_continuous (z : E) (c : Real) : Continuous (axisStretch z c) :=
  continuous_id.add ((continuous_const.mul
    (continuous_const.max (continuous_id.inner continuous_const))).smul continuous_const)

private theorem projection_pos (a b t : Real) (hb : 0 <= b) :
    max 0 (a + b * max 0 t) = max 0 (max a (a + b*t)) := by
  rw [mul_max_of_nonneg _ _ hb, mul_zero, <- max_add_add_left, add_zero]

private theorem projection_neg (a b t : Real) (hb : b <= 0) :
    max 0 (a + b * max 0 t) =
      max 0 a + max 0 (a + b*t) - max 0 (max a (a + b*t)) := by
  rcases le_total 0 t with ht | ht
  case inl =>
    have h := mul_nonpos_of_nonpos_of_nonneg hb ht
    rw [max_eq_right ht, max_eq_left (show a+b*t <= a by linarith only [h])]
    ring
  case inr =>
    have h := mul_nonneg_of_nonpos_of_nonpos hb ht
    rw [max_eq_left ht, mul_zero, add_zero,
      max_eq_right (show a <= a+b*t by linarith only [h])]
    ring

variable [FiniteDimensional Real E]

private theorem projection_vector (l : LinearMap (RingHom.id Real) E Real) :
    Exists fun x : E => forall u : E, l u = inner Real u x := by
  let f := stdOrthonormalBasis Real E
  refine Exists.intro (Finset.sum Finset.univ (fun i => HSMul.hSMul (l (f i)) (f i))) ?_
  intro u
  have h := congrArg l (f.sum_repr' u)
  rw [map_sum] at h
  rw [<- h, inner_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [l.map_smul, smul_eq_mul, real_inner_smul_right, real_inner_comm u, mul_comm]

private def projectMap (l : LinearMap (RingHom.id Real) E Real)
    (f : E -> E) (hf : Continuous f) :
    ContinuousMap (Metric.sphere (0 : E) 1) Real :=
  ContinuousMap.mk (fun u => l (f u.val))
    (l.continuous_of_finiteDimensional.comp (hf.comp continuous_subtype_val))

variable [DecidableEq E]

omit [FiniteDimensional Real E] in
theorem spherePeak_triple_mem (x y z : E) :
    Membership.mem (triangleSpan E) (spherePeak (tripleSet x y z)) :=
  Submodule.subset_span (Exists.intro (x,y,z) rfl)

omit [FiniteDimensional Real E] [DecidableEq E] in
private theorem projection_stretch (l : LinearMap (RingHom.id Real) E Real)
    (z : E) (c : Real) (u : E) :
    l (axisStretch z c u) = l u + (c * l z) * max 0 (inner Real u z) := by
  rw [axisStretch, map_add, l.map_smul, smul_eq_mul]
  ring

private def clip {A : Type*} [TopologicalSpace A] (f : ContinuousMap A Real) :
    ContinuousMap A Real :=
  ContinuousMap.mk (fun x => max 0 (f x)) (continuous_const.max f.continuous)

private theorem clip_integrable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {W : Type*} [MeasurableSpace W] {m : Measure W}
    {g : W -> ContinuousMap A Real} (hg : Integrable g m) :
    Integrable (fun w => clip (g w)) m := by
  have lip : LipschitzWith 1 (clip (A := A)) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro f h
    rw [NNReal.coe_one, one_mul]
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    refine le_trans ?_ (ContinuousMap.dist_apply_le_dist (f := f) (g := h) x)
    change dist (max 0 (f x)) (max 0 (h x)) <= _
    rw [Real.dist_eq, Real.dist_eq, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  refine hg.mono (lip.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall ?_)
  intro w
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  apply le_trans _ ((g w).norm_coe_le_norm x)
  change Norm.norm (max 0 (g w x)) <= _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

variable {W : Type*} [MeasurableSpace W] (m : Measure W)
    (l : W -> LinearMap (RingHom.id Real) E Real)

private theorem closed_span_integral {A : Type*} [NormedAddCommGroup A]
    [NormedSpace Real A] [CompleteSpace A] (V : Submodule Real A)
    (g : W -> A) (hg : Integrable g m) (mem : forall w, Membership.mem V (g w)) :
    Membership.mem V.topologicalClosure (integral m g) := by
  let Q := V.topologicalClosure
  have hQ : IsClosed (Q : Set A) := V.isClosed_topologicalClosure
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  change Q.mkQL (integral m g) = 0
  rw [<- Q.mkQL.integral_comp_comm hg]
  have h (w : W) : Q.mkQL (g w) = 0 :=
    (Submodule.Quotient.mk_eq_zero Q).mpr (V.le_topologicalClosure (mem w))
  simp only [h, integral_zero]

omit [DecidableEq E] in
private theorem integrable_projection (fin : forall x, Integrable (fun w => l w x) m)
    (f : E -> E) (hf : Continuous f) :
    Integrable (fun w => projectMap (l w) f hf) m := by
  let b := stdOrthonormalBasis Real E
  let a := (Finset.univ : Finset (Fin (Module.finrank Real E)))
  let g := fun i => projectMap (innerSL Real (b i)).toLinearMap f hf
  have eq (w : W) : projectMap (l w) f hf =
      Finset.sum a (fun i => HSMul.hSMul (l w (b i)) (g i)) := by
    apply ContinuousMap.ext
    intro u
    rw [ContinuousMap.sum_apply]
    have h := congrArg (l w) (b.sum_repr' (f u.val))
    rw [map_sum] at h
    change l w (f u.val) = _
    rw [<- h]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [(l w).map_smul, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  simp only [eq]
  exact integrable_finsetSum a (fun i _ => (fin (b i)).smul_const (g i))

/-- A projected stretch has a signed representation using at most
    one triangle and two segments. No symmetry of the projections
    and no sign restriction on the stretch are needed. -/
theorem axisStretch_projection_mem (p : LinearMap (RingHom.id Real) E Real)
    (z : E) (c : Real) :
    Membership.mem (triangleSpan E)
      (ContinuousMap.mk (fun u : Metric.sphere (0 : E) 1 => max 0 (p (axisStretch z c u.val)))
        (continuous_const.max (p.continuous_of_finiteDimensional.comp
          ((axisStretch_continuous z c).comp continuous_subtype_val)))) := by
  change Membership.mem (triangleSpan E)
    (clip (projectMap p (axisStretch z c) (axisStretch_continuous z c)))
  have ex := projection_vector p
  let x := ex.choose
  let b := c * p z
  let y := x + HSMul.hSMul b z
  have hx (u : E) : inner Real u x = p u := (ex.choose_spec u).symm
  have hy (u : E) : inner Real u y = p u + b * inner Real u z := by
    unfold y
    rw [inner_add_right, real_inner_smul_right, hx]
  have h (v w : E) (u : Metric.sphere (0 : E) 1) :
      spherePeak (tripleSet 0 v w) u =
        max 0 (max (inner Real u.val v) (inner Real u.val w)) := by
    change innerPeak _ u.val = _
    rw [innerPeak_triple, inner_zero_right]
  rcases le_total 0 b with hb | hb
  case inl =>
    have val : clip (projectMap p (axisStretch z c) (axisStretch_continuous z c)) =
        spherePeak (tripleSet 0 x y) := by
      apply ContinuousMap.ext
      intro u
      rw [h, hx, hy]
      change max 0 (p (axisStretch z c u.val)) = _
      rw [projection_stretch]
      exact projection_pos _ b _ hb
    rw [val]
    exact spherePeak_triple_mem 0 x y
  case inr =>
    let f := spherePeak (tripleSet 0 x x) + spherePeak (tripleSet 0 y y) -
      spherePeak (tripleSet 0 x y)
    have val : clip (projectMap p (axisStretch z c) (axisStretch_continuous z c)) = f := by
      apply ContinuousMap.ext
      intro u
      unfold f
      rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, h, h, h, max_self,
        max_self, hx, hy]
      change max 0 (p (axisStretch z c u.val)) = _
      rw [projection_stretch]
      exact projection_neg _ b _ hb
    rw [val]
    exact (triangleSpan E).sub_mem ((triangleSpan E).add_mem
      (spherePeak_triple_mem 0 x x) (spherePeak_triple_mem 0 y y)) (spherePeak_triple_mem 0 x y)

/-- The calibrated positive projection identity passes to functions
    with values in the closed span. Integration and evaluation commute. -/
theorem axisStretch_norm_mem {k : Real}
    (seg : forall x, width m l k (insert 0 {x}) = Norm.norm x) (z : E) (c : Real) :
    Membership.mem (triangleSpan E).topologicalClosure
      (ContinuousMap.mk (fun u : Metric.sphere (0 : E) 1 => Norm.norm (axisStretch z c u.val))
        (((axisStretch_continuous z c).comp continuous_subtype_val).norm)) := by
  let f := axisStretch z c
  have hf := axisStretch_continuous z c
  let g := fun w => clip (projectMap (l w) f hf)
  have fin : Integrable g m :=
    clip_integrable (integrable_projection m l (segment_moments m l seg).1 f hf)
  have h := closed_span_integral m (triangleSpan E) g fin
    (fun w => axisStretch_projection_mem (l w) z c)
  have eq : ContinuousMap.mk (fun u : Metric.sphere (0 : E) 1 => Norm.norm (f u.val))
      ((hf.comp continuous_subtype_val).norm) = HSMul.hSMul k (integral m g) := by
    apply ContinuousMap.ext
    intro u
    rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply fin, smul_eq_mul]
    have e := seg (f u.val)
    simp only [width, peak_pair] at e
    exact e.symm
  rw [eq]
  exact (triangleSpan E).topologicalClosure.smul_mem k h

omit [DecidableEq E] [FiniteDimensional Real E] in
theorem axisStretch_norm_sq (z u : E) (hz : Norm.norm z = 1) (c : Real) :
    Norm.norm (axisStretch z c u) ^ 2 =
      Norm.norm u ^ 2 + (2*c + c^2) * (max 0 (inner Real u z)) ^ 2 := by
  rw [axisStretch, norm_add_sq_real, norm_smul, hz, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_smul_right]
  rcases le_total 0 (inner Real u z) with h | h
  case inl =>
    rw [max_eq_right h]
    ring
  case inr =>
    rw [max_eq_left h]
    ring

/-- Square root of one plus a multiple of the squared positive
    part of a coordinate, restricted to unit directions. -/
def stretchRoot (z : E) (t : Real) : ContinuousMap (Metric.sphere (0 : E) 1) Real :=
  ContinuousMap.mk (fun u => Real.sqrt (1 + t * (max 0 (inner Real u.val z)) ^ 2))
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul
      ((continuous_const.max (continuous_subtype_val.inner continuous_const)).pow 2))))

/-- Segment calibration generates a full ray of square-root
    functions in the uniform closed span for each unit axis. -/
theorem stretchRoot_mem {k : Real}
    (seg : forall x, width m l k (insert 0 {x}) = Norm.norm x)
    {z : E} (hz : Norm.norm z = 1) {t : Real} (ht : 0 <= t) :
    Membership.mem (triangleSpan E).topologicalClosure (stretchRoot z t) := by
  let c := Real.sqrt (1+t) - 1
  have hc : 2*c + c^2 = t := by
    unfold c
    linarith only [Real.sq_sqrt (show 0 <= 1+t by linarith only [ht])]
  have eq : stretchRoot z t =
      ContinuousMap.mk (fun u : Metric.sphere (0 : E) 1 => Norm.norm (axisStretch z c u.val))
        (((axisStretch_continuous z c).comp continuous_subtype_val).norm) := by
    apply ContinuousMap.ext
    intro u
    have hu := Metric.mem_sphere.mp u.property
    rw [dist_zero_right] at hu
    have h := axisStretch_norm_sq z u.val hz c
    rw [hu, one_pow, hc] at h
    change Real.sqrt (1 + t * (max 0 (inner Real u.val z))^2) = Norm.norm _
    rw [<- h, Real.sqrt_sq (norm_nonneg _)]
  rw [eq]
  exact axisStretch_norm_mem m l seg z c

end TensorGeometry.Classes

end
