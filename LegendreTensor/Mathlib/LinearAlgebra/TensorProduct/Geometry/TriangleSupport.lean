/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireDiagonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact

/-!
# From support estimates to finite triangle comparisons

A uniform support error on the unit sphere can be paid for by a
single box of segments. The total price in dimension d is twice d
times the error. Separation and the two resulting convex containments
use no spectral hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open ProjectionOverlap
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]

/-- Support in a direction of the inner product space. -/
def innerPeak (s : Finset E) (u : E) : Real :=
  peak s (innerSL Real u).toLinearMap

theorem innerPeak_spec {s : Finset E} (hs : s.Nonempty) (u : E) :
    (forall x, Membership.mem s x -> inner Real u x <= innerPeak s u) /\
    (Exists fun x => Membership.mem s x /\ inner Real u x = innerPeak s u) :=
  peak_spec s hs (innerSL Real u).toLinearMap

/-- Unit directions suffice for testing membership in a finite
    convex hull, even in an incomplete inner product space. -/
theorem subset_hull_of_innerPeak_le {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : forall u : E, Norm.norm u = 1 -> innerPeak s u <= innerPeak t u) :
    Set.Subset (s : Set E) (convexHull Real (t : Set E)) := by
  intro x hx
  by_contra out
  have sub := subset_convexHull Real (t : Set E)
  have ne := (Finset.coe_nonempty.mpr ht).mono sub
  have cp := (t.finite_toSet.isCompact_convexHull Real).isComplete
  have cv := convex_convexHull Real (t : Set E)
  have point := exists_norm_eq_iInf_of_complete_convex ne cp cv x
  let y := point.choose
  have hy : Membership.mem (convexHull Real (t : Set E)) y := point.choose_spec.1
  have nz : Not (x = y) := fun hxy => out (by rwa [hxy])
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr nz)
  let u := HSMul.hSMul (1 / Norm.norm (x-y)) (x-y)
  have hp : 0 < 1 / Norm.norm (x-y) := one_div_pos.mpr pos
  have unit : Norm.norm u = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg hp.le, div_mul_eq_mul_div, one_mul, div_self pos.ne']
  have maxT := (innerPeak_spec ht u).2
  have cmp := ((innerPeak_spec hs u).1 x hx).trans (h u unit)
  rw [<- maxT.choose_spec.2] at cmp
  unfold u at cmp
  rw [real_inner_smul_left, real_inner_smul_left] at cmp
  have lower := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp point.choose_spec.2
    maxT.choose (sub maxT.choose_spec.1)
  rw [inner_sub_right] at lower
  have strict := real_inner_self_eq_norm_sq (x-y)
  rw [inner_sub_right] at strict
  linarith only [strict, lower, le_of_mul_le_mul_left cmp hp, pow_pos pos 2]

variable [DecidableEq E]

theorem innerPeak_add {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty) (u : E) :
    innerPeak (s+t) u = innerPeak s u + innerPeak t u := by
  have a := innerPeak_spec hs u
  have b := innerPeak_spec ht u
  have c := innerPeak_spec (Finset.add_nonempty.mpr (And.intro hs ht)) u
  apply le_antisymm
  next =>
    have e := Finset.mem_add.mp c.2.choose_spec.1
    have d := e.choose_spec.2
    rw [<- c.2.choose_spec.2, <- d.choose_spec.2, inner_add_right]
    exact add_le_add (a.1 _ e.choose_spec.1) (b.1 _ d.choose_spec.1)
  next =>
    have bound := c.1 _ (Finset.add_mem_add a.2.choose_spec.1 b.2.choose_spec.1)
    rwa [inner_add_right, a.2.choose_spec.2, b.2.choose_spec.2] at bound

theorem innerPeak_triple (x y z u : E) :
    innerPeak (tripleSet x y z) u =
      max (inner Real u x) (max (inner Real u y) (inner Real u z)) := by
  unfold tripleSet
  have ne : (insert x (insert y {z}) : Finset E).Nonempty := Finset.insert_nonempty _ _
  rw [innerPeak, peak, dite_eq_left ne,
    Finset.sup'_insert (Finset.insert_nonempty _ _),
    Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton]
  rfl

theorem innerPeak_nil (u : E) : innerPeak (triangleSum []) u = 0 := by
  change innerPeak {0} u = 0
  rw [innerPeak, peak, dite_eq_left (Finset.singleton_nonempty _), Finset.sup'_singleton, map_zero]

theorem innerPeak_cons (t : Prod E (Prod E E)) (ts : List (Prod E (Prod E E))) (u : E) :
    innerPeak (triangleSum (t :: ts)) u =
      innerPeak (triangleSum ts) u +
        max (inner Real u t.1) (max (inner Real u t.2.1) (inner Real u t.2.2)) := by
  change innerPeak (triangleSum ts + tripleSet t.1 t.2.1 t.2.2) u = _
  have ne : (tripleSet t.1 t.2.1 t.2.2).Nonempty := Finset.insert_nonempty _ _
  rw [innerPeak_add (triangleSum_nonempty ts) ne, innerPeak_triple]

private def errorSegment (r : Real) (x : E) : Prod E (Prod E E) :=
  let v := HSMul.hSMul r x
  (v, -v, -v)

omit [DecidableEq E] in
private theorem segment_support (x u : E) {r : Real} (hr : 0 <= r) :
    let t := errorSegment r x
    max (inner Real u t.1) (max (inner Real u t.2.1) (inner Real u t.2.2)) =
      r * abs (inner Real x u) := by
  simp only [errorSegment, max_self, inner_neg_right, real_inner_smul_right]
  rw [real_inner_comm x u, <- abs_eq_max_neg, abs_mul, abs_of_nonneg hr]

omit [DecidableEq E] in
private theorem segment_price (x : E) (hx : Norm.norm x = 1) {r : Real} (hr : 0 <= r) :
    let t := errorSegment r x
    (dist t.1 t.2.1 + dist t.2.1 t.2.2 + dist t.2.2 t.1) / 2 = 2 * r := by
  let v := HSMul.hSMul r x
  change (dist v (-v) + dist (-v) (-v) + dist (-v) v) / 2 = 2 * r
  have h : Norm.norm v = r := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg hr, hx, mul_one]
  rw [dist_self, dist_comm (-v) v, dist_eq_norm_sub, sub_neg_eq_add,
    <- two_smul Real v, norm_smul, Real.norm_of_nonneg (show 0 <= (2 : Real) by linarith), h]
  ring

private theorem box_support {I : Type*} (f : I -> E) (is : List I)
    (u : E) {r : Real} (hr : 0 <= r) :
    innerPeak (triangleSum (is.map (fun i => errorSegment r (f i)))) u =
      r * (is.map (fun i => abs (inner Real (f i) u))).sum := by
  induction is with
  | nil => rw [List.map_nil, List.map_nil, innerPeak_nil, List.sum_nil, mul_zero]
  | cons i is ih =>
    rw [List.map_cons, List.map_cons, innerPeak_cons, ih, segment_support _ _ hr,
      List.sum_cons, mul_add, add_comm]

/-- A box of d segments pays for an error in every direction.
    This includes dimension zero, with an empty list. -/
theorem exists_triangle_box (E : Type*) [NormedAddCommGroup E] [InnerProductSpace Real E]
    [DecidableEq E] [FiniteDimensional Real E] {r : Real} (hr : 0 <= r) :
    Exists fun ts : List (Prod E (Prod E E)) =>
      triangleBudget ts = 2 * (Module.finrank Real E : Real) * r /\
      forall u : E, r * Norm.norm u <= innerPeak (triangleSum ts) u := by
  let d := Module.finrank Real E
  let f := stdOrthonormalBasis Real E
  let a := (Finset.univ : Finset (Fin d))
  refine Exists.intro (a.toList.map (fun i => errorSegment r (f i))) (And.intro ?_ ?_)
  next =>
    unfold triangleBudget
    rw [List.map_map, <- List.sum_toFinset _ a.nodup_toList, Finset.toList_toFinset]
    trans Finset.sum a (fun _ => 2 * r)
    next =>
      refine Finset.sum_congr rfl ?_
      intro i _
      exact segment_price (f i) (f.orthonormal.norm_eq_one i) hr
    next =>
      unfold a d
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  next =>
    intro u
    rw [box_support f a.toList u hr, <- List.sum_toFinset _ a.nodup_toList,
      Finset.toList_toFinset]
    apply mul_le_mul_of_nonneg_left _ hr
    have h := norm_sum_le a (fun i => HSMul.hSMul (inner Real (f i) u) (f i))
    unfold a at h
    rw [f.sum_repr' u] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl ?_))
    intro i _
    rw [norm_smul, f.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs]

/-- The same box suffices for both signs of the approximation error. -/
theorem triangleBracket_of_support [FiniteDimensional Real E]
    {s : Finset E} (hs : s.Nonempty) (p q : List (Prod E (Prod E E)))
    {r : Real} (hr : 0 <= r)
    (err : forall u : E, Norm.norm u = 1 ->
      abs (innerPeak s u - (innerPeak (triangleSum p) u - innerPeak (triangleSum q) u)) <= r) :
    Exists fun e => TriangleBracket s p q e /\
      triangleBudget e = 2 * (Module.finrank Real E : Real) * r := by
  have box := exists_triangle_box E hr
  let e := box.choose
  have hn := triangleSum_nonempty e
  have hp := triangleSum_nonempty p
  have hq := triangleSum_nonempty q
  have hsq := Finset.add_nonempty.mpr (And.intro hs hq)
  have bound (u : E) (hu : Norm.norm u = 1) : r <= innerPeak (triangleSum e) u := by
    have h := box.choose_spec.2 u
    rwa [hu, mul_one] at h
  refine Exists.intro e (And.intro (And.intro ?_ ?_) box.choose_spec.1)
  next =>
    apply subset_hull_of_innerPeak_le hsq (Finset.add_nonempty.mpr (And.intro hp hn))
    intro u hu
    rw [innerPeak_add hs hq, innerPeak_add hp hn]
    linarith only [(abs_le.mp (err u hu)).2, bound u hu]
  next =>
    apply subset_hull_of_innerPeak_le hp (Finset.add_nonempty.mpr (And.intro hsq hn))
    intro u hu
    rw [innerPeak_add hsq hn, innerPeak_add hs hq]
    linarith only [(abs_le.mp (err u hu)).1, bound u hu]

/-- Reduction to signed uniform approximation on unit directions.
    The chosen tolerance works without a positive dimension assumption. -/
theorem triangleApprox_of_support [FiniteDimensional Real E]
    {s : Finset E} (hs : s.Nonempty)
    (approx : forall r : Real, 0 < r -> Exists fun p => Exists fun q =>
      forall u : E, Norm.norm u = 1 ->
        abs (innerPeak s u - (innerPeak (triangleSum p) u - innerPeak (triangleSum q) u)) <= r) :
    TriangleApprox s := by
  intro b hb
  let a := 2 * (Module.finrank Real E : Real)
  have ha : 0 <= a := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hp : 0 < a + 1 := by linarith only [ha]
  let r := b / (a + 1)
  have hr : 0 < r := div_pos hb hp
  have ex := approx r hr
  have box := triangleBracket_of_support hs ex.choose ex.choose_spec.choose hr.le
    ex.choose_spec.choose_spec
  refine Exists.intro _ (Exists.intro _ (Exists.intro box.choose
    (And.intro box.choose_spec.1 ?_)))
  rw [box.choose_spec.2]
  have eq : (a+1) * r = b := by
    unfold r
    rw [<- mul_div_assoc, mul_comm, mul_div_assoc, div_self hp.ne', mul_one]
  change a * r < b
  linarith only [hr, eq]

/-- Support of a finite configuration on the unit sphere. -/
def spherePeak (s : Finset E) : ContinuousMap (Metric.sphere (0 : E) 1) Real :=
  ContinuousMap.mk (fun u => innerPeak s u.val) (by
    by_cases hs : s.Nonempty
    case neg =>
      simp only [innerPeak, peak, dite_eq_right hs]
      exact continuous_const
    case pos =>
      let f := fun x : E => fun u : Metric.sphere (0 : E) 1 => inner Real u.val x
      simp only [innerPeak, peak, dite_eq_left hs]
      exact Continuous.finset_sup'_apply (f := f) hs
        (fun _ _ => continuous_subtype_val.inner continuous_const))

/-- Real linear span before taking uniform limits. -/
def triangleSpan (E : Type*) [NormedAddCommGroup E] [InnerProductSpace Real E]
    [DecidableEq E] : Submodule Real (ContinuousMap (Metric.sphere (0 : E) 1) Real) :=
  Submodule.span Real (Set.range (fun t : Prod E (Prod E E) =>
    spherePeak (tripleSet t.1 t.2.1 t.2.2)))

theorem innerPeak_append (p q : List (Prod E (Prod E E))) (u : E) :
    innerPeak (triangleSum (p ++ q)) u =
      innerPeak (triangleSum p) u + innerPeak (triangleSum q) u := by
  induction p with
  | nil => rw [List.nil_append, innerPeak_nil, zero_add]
  | cons t p ih =>
    rw [List.cons_append, innerPeak_cons, ih, innerPeak_cons]
    exact add_right_comm _ _ _

private theorem scaled_triangle (t : Prod E (Prod E E)) (c : Real) (hc : 0 <= c) :
    Exists fun p : List (Prod E (Prod E E)) => forall u : E,
      c * innerPeak (tripleSet t.1 t.2.1 t.2.2) u = innerPeak (triangleSum p) u := by
  let v : Prod E (Prod E E) :=
    (HSMul.hSMul c t.1, HSMul.hSMul c t.2.1, HSMul.hSMul c t.2.2)
  refine Exists.intro [v] ?_
  intro u
  rw [innerPeak_cons, innerPeak_nil, zero_add, innerPeak_triple]
  simp only [v, real_inner_smul_right, mul_max_of_nonneg _ _ hc]

/-- Every real linear combination of triangle supports can be
    represented by the difference of just two triangle sums. -/
theorem signed_triangles_of_mem_span
    {f : ContinuousMap (Metric.sphere (0 : E) 1) Real}
    (hf : Membership.mem (triangleSpan E) f) :
    Exists fun p => Exists fun q => forall u : Metric.sphere (0 : E) 1,
      f u = innerPeak (triangleSum p) u.val - innerPeak (triangleSum q) u.val := by
  suffices h : forall c : Real, Exists fun p => Exists fun q =>
      forall u : Metric.sphere (0 : E) 1,
        c * f u = innerPeak (triangleSum p) u.val - innerPeak (triangleSum q) u.val by
    simpa only [one_mul] using h 1
  unfold triangleSpan at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rw [<- hg.choose_spec]
    intro c
    rcases le_total 0 c with hc | hc
    case inl =>
      have h := scaled_triangle hg.choose c hc
      refine Exists.intro h.choose (Exists.intro [] ?_)
      intro u
      rw [innerPeak_nil, sub_zero]
      exact h.choose_spec u.val
    case inr =>
      have h := scaled_triangle hg.choose (-c) (neg_nonneg.mpr hc)
      refine Exists.intro [] (Exists.intro h.choose ?_)
      intro u
      rw [innerPeak_nil, <- h.choose_spec, neg_mul, zero_sub, neg_neg]
      rfl
  | zero =>
    intro c
    refine Exists.intro [] (Exists.intro [] ?_)
    intro u
    rw [ContinuousMap.zero_apply, mul_zero, sub_self]
  | add f g _ _ ih jh =>
    intro c
    have x := ih c
    have y := jh c
    refine Exists.intro (x.choose ++ y.choose)
      (Exists.intro (x.choose_spec.choose ++ y.choose_spec.choose) ?_)
    intro u
    rw [ContinuousMap.add_apply, mul_add, x.choose_spec.choose_spec,
      y.choose_spec.choose_spec, innerPeak_append, innerPeak_append]
    ring
  | smul c f _ ih =>
    intro a
    simp only [ContinuousMap.smul_apply, smul_eq_mul, <- mul_assoc]
    exact ih (a*c)

/-- Membership in the uniform closed span of triangle supports
    produces finite brackets of arbitrarily small total error. -/
theorem triangleApprox_of_mem_closure [FiniteDimensional Real E]
    {s : Finset E} (hs : s.Nonempty)
    (h : Membership.mem (triangleSpan E).topologicalClosure (spherePeak s)) :
    TriangleApprox s := by
  apply triangleApprox_of_support hs
  intro r hr
  have close := Metric.mem_closure_iff.mp
    (show Membership.mem (closure ((triangleSpan E) : Set _)) (spherePeak s) from h) r hr
  have ts := signed_triangles_of_mem_span close.choose_spec.1
  refine Exists.intro ts.choose (Exists.intro ts.choose_spec.choose ?_)
  intro u hu
  let v : Metric.sphere (0 : E) 1 := Subtype.mk u (by
    rw [Metric.mem_sphere, dist_zero_right, hu])
  have cmp := (ContinuousMap.dist_apply_le_dist (f := spherePeak s)
    (g := close.choose) v).trans close.choose_spec.2.le
  rw [Real.dist_eq, ts.choose_spec.choose_spec v] at cmp
  exact cmp

end TensorGeometry.Classes

end
