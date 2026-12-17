/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Analysis.InnerProductSpace.ProjectionOverlap
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating the finite overlap estimate

The sum of width increments for the local velocity sets is at most
the original width plus a term proportional to the inverse scale.
Only integrability of individual projections and normalization of
the absolute first moments are used. The argument compares finite
sums and retains all contributions from tied directions.
-/

set_option autoImplicit false

noncomputable section

namespace ProjectionOverlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]

/-- Support of a finite set in a linear direction. We assign zero to
    the empty set. All support comparisons below use nonempty sets. -/
def peak (s : Finset E) (l : LinearMap (RingHom.id Real) E Real) : Real :=
  if h : s.Nonempty then s.sup' h l else 0

theorem peak_spec (s : Finset E) (hs : s.Nonempty) (l : LinearMap (RingHom.id Real) E Real) :
    (forall v, Membership.mem s v -> l v <= peak s l) /\
    (Exists fun v => Membership.mem s v /\ l v = peak s l) := by
  rw [peak, dite_eq_left hs]
  have top := Finset.exists_mem_eq_sup' hs l
  exact And.intro (fun _ hv => Finset.le_sup' l hv)
    (Exists.intro top.choose (And.intro top.choose_spec.1 top.choose_spec.2.symm))

private theorem peak_insert [DecidableEq E] (s : Finset E) (hs : s.Nonempty)
    (v : E) (l : LinearMap (RingHom.id Real) E Real) :
    peak (insert v s) l = max (l v) (peak s l) := by
  have h : (insert v s).Nonempty := Finset.insert_nonempty _ _
  rw [peak, dite_eq_left h, peak, dite_eq_left hs, Finset.sup'_insert hs]

/-- Velocity vectors seen from the base point v after dilation. -/
def velocities [DecidableEq E] (s : Finset E) (r : Real) (v : E) : Finset E :=
  s.image (fun u => HSMul.hSMul r (u-v))

/-- Adding v contributes the excess over the best competing velocity. -/
theorem peak_difference [DecidableEq E] (s : Finset E) (hs : s.Nonempty)
    {r : Real} (hr : 0 <= r) (v : E) (l : LinearMap (RingHom.id Real) E Real) :
    peak (insert v (velocities s r v)) l - peak (velocities s r v) l =
      max 0 (l v - r*(peak s l - l v)) := by
  have ht : (velocities s r v).Nonempty := hs.image _
  have eq (u : E) : l (HSMul.hSMul r (u-v)) = r*(l u-l v) := by
    rw [l.map_smul, map_sub, smul_eq_mul]
  have h : peak (velocities s r v) l = r*(peak s l - l v) := by
    have data := peak_spec s hs l
    apply le_antisymm
    next =>
      rw [peak, dite_eq_left ht]
      refine Finset.sup'_le _ _ fun x hx => ?_
      have k := Finset.mem_image.mp hx
      rw [<- k.choose_spec.2, eq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (data.1 _ k.choose_spec.1) le_rfl) hr
    next =>
      have k := data.2
      have w := (peak_spec _ ht l).1 _ (Finset.mem_image_of_mem _ k.choose_spec.1)
      rwa [eq, k.choose_spec.2] at w
  rw [peak_insert _ ht, h, <- max_sub_sub_right, sub_self, max_comm]

/-- An origin anywhere in the convex hull suffices, including on its
    relative boundary. -/
theorem peak_nonneg (s : Finset E) (hs : s.Nonempty)
    (origin : convexHull Real (s : Set E) 0) (l : LinearMap (RingHom.id Real) E Real) :
    0 <= peak s l := by
  let C : Set E := fun x => l x <= peak s l
  have conv : Convex Real C := by
    intro x hx y hy a b ha hb hab
    change l (HSMul.hSMul a x + HSMul.hSMul b y) <= peak s l
    rw [map_add, l.map_smul, l.map_smul, smul_eq_mul, smul_eq_mul]
    have k := add_le_add (mul_le_mul_of_nonneg_left (show l x <= peak s l from hx) ha)
      (mul_le_mul_of_nonneg_left (show l y <= peak s l from hy) hb)
    rwa [<- add_mul, hab, one_mul] at k
  have sub : Set.Subset (s : Set E) C := fun x hx => (peak_spec s hs l).1 x hx
  have h : l 0 <= peak s l := convexHull_min sub conv origin
  rwa [map_zero] at h

/-- The support of a segment from the origin is a positive part. -/
theorem peak_pair [DecidableEq E] (x : E) (f : LinearMap (RingHom.id Real) E Real) :
    peak (insert 0 {x}) f = max 0 (f x) := by
  rw [peak_insert _ (Finset.singleton_nonempty x), map_zero, peak,
    dite_eq_left (Finset.singleton_nonempty x), Finset.sup'_singleton]

private theorem difference (x : Real) : max 0 x - max 0 (-x) = x := by
  rcases le_total 0 x with h | h
  case inl => rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  case inr => rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem absolute (x : Real) : abs x = max 0 x + max 0 (-x) := by
  rcases le_total 0 x with h | h
  case inl => rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  case inr => rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

open MeasureTheory

variable {U : Type*} [MeasurableSpace U] (m : Measure U)
    (l : U -> LinearMap (RingHom.id Real) E Real)
    (finite : forall v, Integrable (fun w => l w v) m)

/-- A common scaled average of support functions in the given
    family of linear directions. -/
def width (k : Real) (s : Finset E) : Real :=
  k * integral m (fun w => peak s (l w))

/-- Segment widths already force integrability of every projection
    and the exact absolute first moments. A zero vector is handled
    directly. For a nonzero vector both positive parts must have
    nonzero integrals by the two directed segment identities. -/
theorem segment_moments [DecidableEq E] {k : Real}
    (segment : forall v, width m l k (insert 0 {v}) = Norm.norm v) :
    (forall v, Integrable (fun w => l w v) m) /\
      forall v, k * integral m (fun w => abs (l w v)) = 2 * Norm.norm v := by
  have pos (v : E) : k * integral m (fun w => max 0 (l w v)) = Norm.norm v := by
    simpa only [width, peak_pair] using segment v
  have ip (v : E) : Integrable (fun w => max 0 (l w v)) m := by
    by_cases h : v = 0
    case pos => simp [h]
    case neg =>
      by_contra hn
      have a := pos v
      rw [integral_undef hn, mul_zero] at a
      exact h (norm_eq_zero.mp a.symm)
  have im (v : E) : Integrable (fun w => max 0 (-(l w v))) m := by
    simpa only [map_neg] using ip (-v)
  constructor
  case left =>
    intro v
    have eq : (fun w => l w v) = fun w => max 0 (l w v) - max 0 (-(l w v)) :=
      funext fun w => (difference _).symm
    rw [eq]
    exact (ip v).sub (im v)
  case right =>
    intro v
    have n : k * integral m (fun w => max 0 (-(l w v))) = Norm.norm v := by
      simpa only [map_neg, norm_neg] using pos (-v)
    simp only [absolute]
    rw [integral_add (ip v) (im v), mul_add, pos, n, two_mul]

include finite

theorem peak_integrable (s : Finset E) : Integrable (fun w => peak s (l w)) m := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [peak]
  | insert v s _ ih =>
    by_cases hs : s.Nonempty
    case pos =>
      simp only [peak_insert s hs]
      exact (finite v).sup ih
    case neg =>
      have e := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp only [Finset.insert_empty, peak, Finset.sup'_singleton]
      exact finite v

private theorem integrable_remainder (x y : E) :
    Integrable (fun w => remainder (l w x) (l w y)) m :=
  ((((finite x).add (finite y)).abs.add ((finite x).sub (finite y)).abs).div_const 2).sub
    (finite y).abs

/-- Each pair is evaluated using just three absolute first moments.
    The direction law need not be continuous or have a density. -/
theorem pair_integral {k : Real}
    (moment : forall x, k * integral m (fun w => abs (l w x)) = 2 * Norm.norm x)
    (v u : E) (r : Real) :
    k * integral m (fun w => remainder (l w v) (l w (HSMul.hSMul r (u-v)))) =
      pairExcess r v u := by
  let d := HSMul.hSMul r (u-v)
  have eq : (fun w => remainder (l w v) (l w d)) =
      fun w => (abs (l w (v+d)) + abs (l w (v-d)))/2 - abs (l w d) := by
    funext w
    rw [map_add, map_sub, remainder]
  have sum : Integrable (fun w => abs (l w (v+d)) + abs (l w (v-d))) m :=
    (finite (v+d)).abs.add (finite (v-d)).abs
  rw [eq, integral_sub (sum.div_const 2) (finite d).abs, integral_div, integral_add
    (finite (v+d)).abs (finite (v-d)).abs, mul_sub, <- mul_div_assoc, mul_add,
    moment, moment, moment]
  change (2 * Norm.norm (v+d) + 2 * Norm.norm (v-d))/2 - 2 * Norm.norm d =
    Norm.norm (v+d) + Norm.norm (v-d) - 2 * Norm.norm d
  ring

/-- A finite-scale estimate for the sum of localized increments.
    The scale r is positive. In particular the average does not
    need a no-ties assumption on the maximizing direction. -/
theorem width_increment [DecidableEq E] {k : Real} (hk : 0 <= k)
    (moment : forall x, k * integral m (fun w => abs (l w x)) = 2 * Norm.norm x)
    (s : Finset E) (hs : s.Nonempty) (origin : convexHull Real (s : Set E) 0)
    {r : Real} (hr : 0 < r) :
    (s.sum fun v => width m l k (insert v (velocities s r v)) -
      width m l k (velocities s r v)) <= width m l k s + penalty s / r := by
  let a := fun v w => peak (insert v (velocities s r v)) (l w) -
    peak (velocities s r v) (l w)
  let b := fun v u w => remainder (l w v) (l w (HSMul.hSMul r (u-v)))
  let c := fun v w => (s.erase v).sum (fun u => b v u w)
  have ia (v : E) (_ : Membership.mem s v) : Integrable (a v) m :=
    (peak_integrable m l finite _).sub (peak_integrable m l finite _)
  have ib (v u : E) (_ : Membership.mem (s.erase v) u) : Integrable (b v u) m :=
    integrable_remainder m l finite _ _
  have ic (v : E) (_ : Membership.mem s v) : Integrable (c v) m :=
    integrable_finsetSum (s.erase v) (ib v)
  have point (w : U) : (s.sum fun v => a v w) <=
      peak s (l w) + s.sum (fun v => c v w) := by
    have h := peak_spec s hs (l w)
    have t := (overlap s (l w) hr.le h.1 h.2).2
    rw [max_eq_right (peak_nonneg s hs origin (l w))] at t
    simp only [a, peak_difference s hs hr.le, c, b, map_smul, map_sub, smul_eq_mul]
    exact t
  have bd : integral m (fun w => s.sum fun v => a v w) <=
      integral m (fun w => peak s (l w) + s.sum fun v => c v w) :=
    integral_mono (integrable_finsetSum s ia)
      ((peak_integrable m l finite s).add (integrable_finsetSum s ic)) point
  rw [integral_finsetSum s ia, integral_add (peak_integrable m l finite s)
    (integrable_finsetSum s ic), integral_finsetSum s ic] at bd
  have scaled := mul_le_mul_of_nonneg_left bd hk
  rw [mul_add, Finset.mul_sum, Finset.mul_sum] at scaled
  refine le_trans (le_of_eq ?_) (scaled.trans (add_le_add le_rfl ?_))
  next =>
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold width a
    rw [integral_sub (peak_integrable m l finite _) (peak_integrable m l finite _), mul_sub]
  next =>
    refine le_trans (le_of_eq ?_) (total_le s hr)
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold c
    rw [integral_finsetSum _ (ib v), Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => pair_integral m l finite moment v u r

end ProjectionOverlap

end
