/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectralSpace

/-!
# Translation invariance and dilation of spectral prices

On a real normed space a common displacement has no cost. For every
nonzero tensor the prices divided by dilation converge to their supremum
on the positive ray. This is a pointwise assertion about real prices.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {X I : Type u} [NormedAddCommGroup X] [NormedSpace Real X]
    {F : Type w} [Field F] {A : I -> Type v} [Fintype I] [forall i, Fintype (A i)]
    {a : Subtype (@IsSiteSet X) -> Real}
    {P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal}

private theorem line_dist (x y : X) (s t : Real) :
    dist (x + HSMul.hSMul s y) (x + HSMul.hSMul t y) = abs (s-t) * Norm.norm y := by
  rw [dist_add_left, dist_eq_norm, <- sub_smul, norm_smul, Real.norm_eq_abs]

private theorem line_origin (x y : X) {s : Real} (hs : 0 <= s) :
    dist (x + HSMul.hSMul s y) x = s * Norm.norm y := by
  simpa only [zero_smul, add_zero, sub_zero, abs_of_nonneg hs] using line_dist x y s 0

private theorem cancel_ratio (x : Real) {s : Real} (hs : 0 < s) : x / s * s = x :=
  ((div_eq_iff hs.ne').mp rfl).symm

/-- Cross-multiplied convexity along independent velocities, with a common time. -/
theorem IsSpectralSystem.secant (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x y : I -> X) {s t : Real}
    (hs : 0 <= s) (hst : s <= t) (ht : 0 < t) :
    t * (spaceValue a P (fun i => x i + HSMul.hSMul s (y i)) T - spaceValue a P x T) <=
      s * (spaceValue a P (fun i => x i + HSMul.hSMul t (y i)) T - spaceValue a P x T) := by
  let w := fun r : Real => fun i => x i + HSMul.hSMul r (y i)
  have c := cancel_ratio s ht
  have left (i : I) : dist (w s i) (w t i) = (1-s/t) * dist (w t i) (x i) := by
    unfold w
    rw [line_dist, line_origin _ _ ht.le, abs_of_nonpos (sub_nonpos.mpr hst),
      <- mul_assoc, sub_mul, c]
    ring
  have right (i : I) : dist (w s i) (x i) = s/t * dist (w t i) (x i) := by
    unfold w
    rw [line_origin _ _ hs, line_origin _ _ ht.le, <- mul_assoc, c]
  have h := H.segment T nz (w t) x (w s) (div_nonneg hs ht.le) ((div_le_one ht).mpr hst)
    left right
  have e (z : Real) := congrArg (fun p : Real => p * z) c
  change t * (spaceValue a P (w s) T - _) <= s * (spaceValue a P (w t) T - _)
  linarith only [mul_le_mul_of_nonneg_left h ht.le, e (spaceValue a P x T),
    e (spaceValue a P (w t) T)]

private theorem translate_le (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) (y : X) :
    spaceValue a P (fun i => x i + y) T <= spaceValue a P x T := by
  let B := Finset.univ.sum (fun i => Norm.norm (x i) *
    (Real.log (Fintype.card (A i)) / Real.log 2))
  let f := fun p => spaceValue a P (fun i => x i + p) T
  have ub (p : X) : f p <= B := by
    have b := H.bound T nz (fun i => x i + p) p
    have d (i : I) : dist (x i + p) p = Norm.norm (x i) := by
      simpa only [zero_add, dist_zero_right] using dist_add_right (x i) (0 : X) p
    simp only [d] at b
    exact (le_abs_self _).trans b
  let z := spaceValue a P x T
  change f y <= z
  apply le_of_not_gt
  intro hy
  have pos : 0 < f y - z := sub_pos.mpr hy
  let t := (B - z + 1) / (f y - z)
  have eq : t * (f y - z) = B - z + 1 := cancel_ratio _ pos
  have le : 1 <= t := by
    apply le_of_mul_le_mul_right _ pos
    rw [eq, one_mul]
    linarith only [ub y]
  have h := H.secant T nz x (fun _ => y) zero_le_one le (zero_lt_one.trans_le le)
  simp only [one_smul, one_mul] at h
  change t * (f y - z) <= f (HSMul.hSMul t y) - z at h
  linarith only [eq, h, ub (HSMul.hSMul t y)]

/-- Translating a placement leaves its price invariant. -/
theorem IsSpectralSystem.translate (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) (y : X) :
    spaceValue a P (fun i => x i + y) T = spaceValue a P x T := by
  apply le_antisymm (translate_le H T nz x y)
  simpa only [add_neg_cancel_right] using translate_le H T nz (fun i => x i + y) (-y)

/-- Normalized real price along a ray. All comparison theorems below
    use strictly positive dilation parameters. -/
def rayPrice (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (x : I -> X) (T : Tensor F A) (s : Real) : Real :=
  spaceValue a P (fun i => HSMul.hSMul s (x i)) T / s

theorem IsSpectralSystem.ray_mono (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X)
    {s t : Real} (hs : 0 < s) (hst : s <= t) :
    rayPrice a P x T s <= rayPrice a P x T t := by
  have ht := hs.trans_le hst
  have z := H.price_single 0 T nz
  rw [spacePrice, ite_eq_right nz, WithBot.coe_inj] at z
  have h := H.secant T nz (fun _ => 0) x hs.le hst ht
  simp only [zero_add, z, sub_zero] at h
  unfold rayPrice
  apply le_of_mul_le_mul_right _ (mul_pos hs ht)
  rw [<- mul_assoc, cancel_ratio _ hs, mul_comm s t, <- mul_assoc, cancel_ratio _ ht]
  exact (mul_comm _ _).le.trans (h.trans (mul_comm _ _).le)

/-- Geometric upper bound for all normalized dilations. -/
def rayBound (A : I -> Type v) [forall i, Fintype (A i)] (x : I -> X) : Real :=
  Finset.univ.sum (fun i => Norm.norm (x i) * (Real.log (Fintype.card (A i)) / Real.log 2))

theorem IsSpectralSystem.ray_le (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) {s : Real} (hs : 0 < s) :
    rayPrice a P x T s <= rayBound A x := by
  have h := H.bound T nz (fun i => HSMul.hSMul s (x i)) 0
  simp only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_assoc,
    <- Finset.mul_sum] at h
  apply le_of_mul_le_mul_right _ hs
  rw [rayPrice, cancel_ratio _ hs, mul_comm]
  exact (le_abs_self _).trans h

/-- Pointwise limit candidate for a fixed placement, taking the supremum
    over the entire positive ray. -/
def rayLimit (a : Subtype (@IsSiteSet X) -> Real)
    (P : forall s : Subtype (@IsSiteSet X), RingHom (Classes.{u, max v u, w} s.val F) NNReal)
    (x : I -> X) (T : Tensor F A) : Real :=
  sSup {z : Real | Exists fun s : Real => And (0 < s) (z = rayPrice a P x T s)}

/-- Optimality over all positive dilation parameters. -/
theorem IsSpectralSystem.ray_lub (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) :
    IsLUB {z : Real | Exists fun s : Real => And (0 < s) (z = rayPrice a P x T s)}
      (rayLimit a P x T) := by
  apply isLUB_csSup
  next => exact Exists.intro _ (Exists.intro 1 (And.intro zero_lt_one rfl))
  next =>
    refine Exists.intro (rayBound A x) ?_
    intro y hy
    rw [hy.choose_spec.2]
    exact H.ray_le T nz x hy.choose_spec.1

/-- The limiting price dominates the original price and stays below
    the transport bound. -/
theorem IsSpectralSystem.ray_bounds (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) :
    And (spaceValue a P x T <= rayLimit a P x T) (rayLimit a P x T <= rayBound A x) := by
  have l := H.ray_lub T nz x
  constructor
  case left =>
    apply l.1
    exact Exists.intro 1 (And.intro zero_lt_one (by simp only [rayPrice, one_smul, div_one]))
  case right =>
    apply l.2
    intro z hz
    rw [hz.choose_spec.2]
    exact H.ray_le T nz x hz.choose_spec.1

/-- Convergence holds as the real parameter tends to infinity. -/
theorem IsSpectralSystem.tendsto_ray (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) :
    Filter.Tendsto (rayPrice a P x T) Filter.atTop (nhds (rayLimit a P x T)) := by
  have l := H.ray_lub T nz x
  apply tendsto_order.mpr
  constructor
  case left =>
    intro b hb
    have e : Exists fun s : Real => And (0 < s) (b < rayPrice a P x T s) := by
      apply Classical.byContradiction
      intro h
      apply hb.not_ge
      apply l.2
      intro y hy
      apply le_of_not_gt
      intro g
      exact h (Exists.intro hy.choose
        (And.intro hy.choose_spec.1 (g.trans_eq hy.choose_spec.2)))
    exact Filter.eventually_atTop.mpr (Exists.intro e.choose (fun t ht =>
      e.choose_spec.2.trans_le (H.ray_mono T nz x e.choose_spec.1 ht)))
  case right =>
    intro b hb
    exact Filter.eventually_atTop.mpr (Exists.intro 1 (fun t ht => lt_of_le_of_lt
      (l.1 (Exists.intro t (And.intro (zero_lt_one.trans_le ht) rfl))) hb))

/-- Positive homogeneity including the origin. -/
theorem IsSpectralSystem.ray_homogeneous (H : IsSpectralSystem a P)
    (T : Tensor F A) (nz : Not (T = 0)) (x : I -> X) {s : Real} (hs : 0 <= s) :
    rayLimit a P (fun i => HSMul.hSMul s (x i)) T = s * rayLimit a P x T := by
  rcases hs.eq_or_lt with z | pos
  case inl =>
    rw [<- z, zero_mul]
    simp only [zero_smul]
    have b := H.ray_bounds T nz (fun _ => 0)
    have e := H.price_single 0 T nz
    rw [spacePrice, ite_eq_right nz, WithBot.coe_inj] at e
    rw [e] at b
    exact le_antisymm (b.2.trans (by simp [rayBound])) b.1
  case inr =>
    let y := fun i => HSMul.hSMul s (x i)
    have eq (t : Real) (ht : 0 < t) : rayPrice a P y T t = s * rayPrice a P x T (t*s) := by
      unfold rayPrice y
      simp only [smul_smul]
      apply (div_eq_iff ht.ne').mpr
      rw [mul_comm s (_ / _), mul_assoc, mul_comm s t, cancel_ratio _ (mul_pos ht pos)]
    have l := H.ray_lub T nz x
    have k := H.ray_lub T nz y
    apply le_antisymm
    next =>
      apply k.2
      intro z hz
      rw [hz.choose_spec.2, eq _ hz.choose_spec.1]
      exact mul_le_mul_of_nonneg_left
        (l.1 (Exists.intro _ (And.intro (mul_pos hz.choose_spec.1 pos) rfl))) hs
    next =>
      have bound : rayLimit a P x T <= rayLimit a P y T / s := by
        apply l.2
        intro z hz
        have ht := div_pos hz.choose_spec.1 pos
        have h := k.1 (show Exists fun t : Real => And (0 < t)
          (rayPrice a P y T (hz.choose / s) = rayPrice a P y T t) from
          Exists.intro _ (And.intro ht rfl))
        rw [eq _ ht, cancel_ratio _ pos] at h
        apply le_of_mul_le_mul_right _ pos
        rw [cancel_ratio _ pos, hz.choose_spec.2, mul_comm]
        exact h
      have m := mul_le_mul_of_nonneg_right bound hs
      rw [cancel_ratio _ pos, mul_comm] at m
      exact m

/-- Every inequality valid at all sufficiently large dilations passes
    to the limiting prices. The two sets of slots need not agree. -/
theorem IsSpectralSystem.ray_compare {J : Type u} [Fintype J]
    {B : J -> Type v} [forall j, Fintype (B j)] (H : IsSpectralSystem a P)
    (T : Tensor F A) (U : Tensor F B) (nz : Not (T = 0)) (nu : Not (U = 0))
    (x : I -> X) (y : J -> X)
    (h : Filter.Eventually (fun t : Real =>
      spaceValue a P (fun i => HSMul.hSMul t (x i)) T <=
        spaceValue a P (fun j => HSMul.hSMul t (y j)) U) Filter.atTop) :
    rayLimit a P x T <= rayLimit a P y U := by
  apply le_of_tendsto_of_tendsto (H.tendsto_ray T nz x) (H.tendsto_ray U nu y)
  exact (h.and (Filter.eventually_ge_atTop 0)).mono
    (fun _ h => div_le_div_of_nonneg_right h.1 h.2)

end TensorGeometry.Classes

end
