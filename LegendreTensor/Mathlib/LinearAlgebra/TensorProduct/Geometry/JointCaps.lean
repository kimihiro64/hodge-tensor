/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedLabels

/-!
# Joint tests on two shared labels

All price caps are imposed at one spectral point. A nonnegative integral
combination turns many tests into one test by multiplying their budgets.
A strict deficit gives a polynomial refutation of the entire constraint set.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} {J K : Type v} {F : Type w}
    [Fintype S] [Fintype J] [Fintype K] [Field F]

variable {I : Type*}

/-- Multiply a finite list of inequalities, with arbitrary natural multiplicities. -/
theorem combine_caps (s : Finset I) (a b k : I -> Nat) (r : I -> NNReal)
    (x y : NNReal) (h : forall i, Membership.mem s i -> x ^ a i * y ^ b i <= r i) :
    x ^ s.sum (fun i => a i * k i) * y ^ s.sum (fun i => b i * k i) <=
      s.prod (fun i => r i ^ k i) := by
  have l := Finset.prod_le_prod (s := s) (f := fun i => (x ^ a i * y ^ b i) ^ k i)
    (g := fun i => r i ^ k i) (fun i hi => pow_le_pow_left' (h i hi) (k i))
  simp only [mul_pow, <- pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at l
  exact l

/-- At a common point every combined budget pays for the recovered alphabet. -/
theorem joint_lower (p q : S -> Prop) (z : J) (w : K) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (s : Finset I) (a b k : I -> Nat) (r : I -> NNReal)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (h : forall i, Membership.mem s i ->
      f (ofTensor (shared F p z)) ^ a i * f (ofTensor (shared F q w)) ^ b i <= r i) :
    (min (Fintype.card J ^ s.sum (fun i => a i * k i))
      (Fintype.card K ^ s.sum (fun i => b i * k i)) : Nat) <=
        (s.prod (fun i => r i ^ k i) : NNReal) :=
  (weighted_lower p q z w o ho ko cover _ _ f hf).trans (combine_caps s a b k r _ _ h)

/-- One cut meets every budget if the first label is erased by that cut
    and the entire second alphabet fits each row. The family may be infinite. -/
theorem joint_endpoint (F : Type w) [Field F] (p q : S -> Prop) (z : J) (w : K)
    (o : S) (ho : p o) (ko : q o) (cover : forall s, Or (p s) (q s))
    (t : S) (ht : Not (p t)) (a b : I -> Nat) (r : I -> NNReal)
    (fits : forall i, (Fintype.card K : NNReal) ^ b i <= r i) :
    Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (forall i,
        f (ofTensor (shared F p z)) ^ a i * f (ofTensor (shared F q w)) ^ b i <= r i) := by
  have e := shared_product_witness F p q z o ho ko cover t ht
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro i
  have h := e.choose_spec.1 (shared_le_card q w)
  rw [map_natCast] at h
  rw [e.choose_spec.2.1, one_pow, one_mul]
  exact (pow_le_pow_left' h (b i)).trans (fits i)

/-- Two individually feasible budgets may be inconsistent at a common point.
    Here each single test is sharp by the weighted minimum for proper supports. -/
theorem opposing_caps (p q : S -> Prop) (z : J) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (large : 1 < Fintype.card J)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (l : f (ofTensor (shared F p z)) ^ 2 * f (ofTensor (shared F q z)) <= Fintype.card J)
    (r : f (ofTensor (shared F p z)) * f (ofTensor (shared F q z)) ^ 2 <= Fintype.card J) :
    False := by
  let m : NNReal := Fintype.card J
  have big : 1 < m := by
    unfold m
    exact_mod_cast large
  have h := weighted_lower p q z z o ho ko cover 1 1 f hf
  rw [pow_one, min_self, pow_one, pow_one] at h
  have pos : 0 < m := zero_lt_one.trans big
  have strict : m * m < m ^ 3 := by
    rw [pow_succ, pow_two]
    exact lt_mul_of_one_lt_right (mul_pos pos pos) big
  refine (not_le_of_gt strict) ((pow_le_pow_left' h 3).trans ?_)
  rw [mul_pow, pow_succ, pow_succ _ 2]
  refine le_trans (le_of_eq ?_) (mul_le_mul' l r)
  ac_rfl

open MvPolynomial

/-- A deficit for one choice of multiplicities refutes the simultaneous system,
    even with further constraints. -/
theorem joint_refutation [Nonempty S] {G : Set (MvPolynomial (Classes.{u, v, w} S F) Real)}
    (p q : S -> Prop) (z : J) (w : K) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (s : Finset I) (a b k : I -> Nat) (r : I -> NNReal)
    (caps : forall i, Membership.mem s i -> G (weightedCap F p q z w (a i) (b i) (r i)))
    (lt : s.prod (fun i => r i ^ k i) <
      ((min (Fintype.card J ^ s.sum (fun i => a i * k i))
        (Fintype.card K ^ s.sum (fun i => b i * k i)) : Nat) : NNReal)) :
    PositiveDerivation (SpectralConstraint G) (-1) := by
  apply Classical.byContradiction
  intro hn
  have e := (exists_spectral_iff G).mpr hn
  apply (not_le_of_gt lt)
  refine joint_lower p q z w o ho ko cover s a b k r e.choose e.choose_spec.1 ?_
  intro i hi
  have t := e.choose_spec.2 _ (caps i hi)
  rw [weightedCap, map_sub, map_mul, eval_C, eval_X, eval_X, sub_nonneg,
    RingHom.comp_apply, RingHom.comp_apply, <- map_mul, map_pow, map_pow] at t
  exact NNReal.coe_le_coe.mp t

end TensorGeometry.Classes

end
