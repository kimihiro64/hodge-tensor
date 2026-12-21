/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepGrid

/-!
# Dyadic height and entrywise modular approximation

Scalar arithmetic for Definition 5.1 and Lemma 5.2 of Arithmetic tensor
geometry. The height charges both denominator and magnitude. The two
errors are allowed to occupy the same entry. We retain the divisible
part through multiplication before estimating the small residual.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Modular

open Sweep

universe u v w

/-- A dyadic whose reduced denominator and magnitude are at most 2^h. -/
def Height (h : Nat) (x : Real) : Prop :=
  And (Cleared 2 h x) (|x| <= (2 : Real) ^ h)

/-- The entry x is y plus a multiple of 2^d and a residual of size
at most 2^(-d). Neither error requires a bound on the other. -/
def Approx (d : Nat) (x y : Real) : Prop :=
  Exists fun g => And (Grid 2 d g) (|x - y - g| * (2 : Real) ^ d <= 1)

variable {h k a d n : Nat} {x y z : Real}

theorem two_mono (le : h <= k) : (2 : Real) ^ h <= 2 ^ k := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) le

theorem Height.mono (hx : Height h x) (le : h <= k) : Height k x := by
  refine And.intro ?_ (hx.2.trans (two_mono le))
  have inc := (hx.1.scale (k - h)).weaken (Nat.zero_le _)
  unfold Cleared
  rw [<- mul_assoc, <- pow_add, Nat.sub_add_cancel le] at inc
  exact inc

theorem Height.mul (hx : Height h x) (hy : Height k y) : Height (h + k) (x * y) := by
  refine And.intro ?_ ?_
  next =>
    unfold Cleared
    rw [pow_add, mul_mul_mul_comm]
    exact hx.1.mul hy.1
  next =>
    rw [abs_mul, pow_add]
    exact mul_le_mul hx.2 hy.2 (abs_nonneg _) (pow_nonneg (by norm_num) _)

theorem height_zero (h : Nat) : Height h 0 := by
  refine And.intro ?_ (by rw [abs_zero]; exact pow_nonneg (by norm_num) _)
  unfold Cleared
  rw [mul_zero]
  exact grid_zero _ _

theorem height_one (h : Nat) : Height h 1 := by
  have one : Height 0 1 := by
    exact And.intro (Exists.intro 1 (by simp)) (by simp)
  exact one.mono (Nat.zero_le _)

variable {J : Type v}

theorem height_product (s : Finset J) (f : J -> Real) (hf : forall j, Height h (f j)) :
    Height (h * s.card) (s.prod f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact height_one _
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.mul_succ, Nat.add_comm]
    exact (hf j).mul ih

variable [Fintype J]

theorem height_sum (f : J -> Real) (hf : forall j, Height h (f j))
    (size : (Fintype.card J : Real) <= (2 : Real) ^ a) :
    Height (h + a) (Finset.univ.sum f) := by
  have den : Cleared 2 h (Finset.univ.sum f) := by
    unfold Cleared
    rw [Finset.mul_sum]
    exact grid_sum _ (fun j => (hf j).1)
  refine And.intro ?_ ?_
  next =>
    have t := (Grid.scale den a).weaken (Nat.zero_le _)
    unfold Cleared
    rw [<- mul_assoc, <- pow_add, Nat.add_comm] at t
    exact t
  next =>
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hf j).2))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left size (pow_nonneg (by norm_num) _)

theorem Approx.refl (d : Nat) (x : Real) : Approx d x x :=
  Exists.intro 0 (And.intro (grid_zero _ _) (by simp))

theorem Approx.weaken (p : Approx n x y) (le : d <= n) : Approx d x y := by
  refine Exists.intro p.choose (And.intro (p.choose_spec.1.weaken le) ?_)
  exact le_trans (mul_le_mul_of_nonneg_left (two_mono le) (abs_nonneg _)) p.choose_spec.2

/-- One spare bit suffices to add the outer and inner residuals. -/
theorem Approx.join (p : Approx (d + 1) x y) (r : Approx (d + 1) y z) :
    Approx d x z := by
  refine Exists.intro (p.choose + r.choose)
    (And.intro ((p.choose_spec.1.add r.choose_spec.1).weaken (Nat.le_succ d)) ?_)
  have e : x - z - (p.choose + r.choose) =
      x - y - p.choose + (y - z - r.choose) := by ring
  rw [e]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (by norm_num) d))
  let g := p.choose
  let f := r.choose
  have m : |x - y - g| * (2 : Real) ^ (d + 1) <= 1 := p.choose_spec.2
  have s : |y - z - f| * (2 : Real) ^ (d + 1) <= 1 := r.choose_spec.2
  change (|x - y - g| + |y - z - f|) * (2 : Real) ^ d <= 1
  rw [pow_succ] at m s
  linarith only [m, s]

/-- A dyadic coefficient loses at most h bits of each type of accuracy. -/
theorem Approx.scale (p : Approx (h + d) x y) (hz : Height h z) :
    Approx d (z * x) (z * y) := by
  have high := hz.1.mul p.choose_spec.1
  rw [Nat.zero_add, mul_assoc] at high
  refine Exists.intro (z * p.choose) (And.intro (unscale (by decide) high) ?_)
  rw [<- mul_sub, <- mul_sub, abs_mul]
  have a := mul_le_mul_of_nonneg_right hz.2 (abs_nonneg (x - y - p.choose))
  apply le_trans (mul_le_mul_of_nonneg_right a (pow_nonneg (by norm_num) d))
  rw [mul_comm ((2 : Real) ^ h), mul_assoc, <- pow_add]
  exact p.choose_spec.2

/-- A sum of at most 2^a terms spends at most a further bits.
The divisible terms add on the unchanged grid, including cancellations. -/
theorem approx_sum {f g : J -> Real}
    (size : (Fintype.card J : Real) <= (2 : Real) ^ a)
    (p : forall j, Approx (d + a) (f j) (g j)) :
    Approx d (Finset.univ.sum f) (Finset.univ.sum g) := by
  let z j := (p j).choose
  let u j := f j - g j - z j
  refine Exists.intro (Finset.univ.sum z)
    (And.intro (grid_sum z (fun j => (p j).choose_spec.1.weaken (Nat.le_add_right d a))) ?_)
  rw [<- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib]
  change |Finset.univ.sum u| * (2 : Real) ^ d <= 1
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0 : Real) < 2) a)
  rw [one_mul, mul_assoc, <- pow_add]
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs u _)
    (pow_nonneg (by norm_num) _))
  rw [Finset.sum_mul]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (p j).choose_spec.2))
  simpa using size

end TensorGeometry.Modular

end
