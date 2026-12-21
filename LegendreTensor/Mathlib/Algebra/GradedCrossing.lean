/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.GroupWithZero.Action.Defs

/-!
# Vanishing across opposite degrees of a graded action

Consider a bigraded action with a distinguished element of degree (1,0).
Below a degree threshold every scalar factors through this element.
Duality bounds the support on negative degrees from the positive side.
Together these facts force every action from negative to strictly
positive first degree to vanish.
-/

set_option autoImplicit false

namespace SemigroupAction

variable {R M : Type*} [CommSemigroup R] [Zero M] [SemigroupAction R M]
    (S : Int -> Int -> R -> Prop) (H : Int -> Int -> M -> Prop)
    (b : R) (hb : S 1 0 b)
    (mul : forall {i j k l : Int} {s : R} {x : M}, S i j s -> H k l x ->
      H (i + k) (j + l) (HSMul.hSMul s x))
    (div : forall {i j : Int} {s : R}, 0 < i -> j < 2 * i -> S i j s ->
      exists t : R, S (i - 1) j t /\ s = t * b)
    (bound : forall {i j : Int} {x : M}, 0 < i -> 2 * i - 1 <= j -> H i j x -> x = 0)
    (center : forall {x : M}, H 0 0 x -> x = 0)
    (pair : M -> M -> Prop)
    (detect : forall {i j : Int} {x : M}, H i j x ->
      (forall y, H (-i) (-j) y -> pair x y) -> x = 0)
    (right : forall x, pair x 0)
    (adj : forall x y, pair x (HSMul.hSMul b y) -> pair (HSMul.hSMul b x) y)
    (zero : forall s : R, HSMul.hSMul s (0 : M) = 0)

include hb mul div bound zero in
/-- Every positive-degree scalar kills a class on the middle column
of positive second degree. -/
theorem smul_eq_zero_of_positive_column {i j k : Int} {s : R} {x : M}
    (hi : 0 < i) (hk : 0 < k) (hs : S i j s) (hx : H 0 k x) :
    HSMul.hSMul s x = 0 := by
  by_cases hj : j < 2 * i
  next =>
    refine (div hi hj hs).elim fun t ht => ?_
    rw [ht.2, mul_smul, bound (by omega) (by omega) (mul hb hx), zero]
  next => exact bound (by omega) (by omega) (mul hs hx)

include hb mul div bound center detect right adj zero in
/-- All products from negative to strictly positive first degree
vanish, for arbitrary second degrees. The pairing predicate means
that the two classes are orthogonal. -/
theorem smul_eq_zero_of_opposite_degrees {p q n k : Int} {s : R} {x : M}
    (hp : 0 < p) (hq : 0 < q) (hs : S (p + q) n s) (hx : H (-q) k x) :
    HSMul.hSMul s x = 0 := by
  by_cases hn : n < 2 * (p + q)
  next =>
    refine (div (by omega) hn hs).elim fun t ht => ?_
    rw [ht.2, mul_smul]
    have step := mul hb hx
    rw [show 0 + k = k by omega, show 1 + -q = -(q - 1) by omega] at step
    by_cases h : 1 < q
    next =>
      have h' : S (p + (q - 1)) n t := by
        rw [show p + (q - 1) = p + q - 1 by omega]
        exact ht.1
      exact smul_eq_zero_of_opposite_degrees hp (by omega) h' step
    next =>
      rw [show -(q - 1) = 0 by omega] at step
      by_cases hk : 0 < k
      next =>
        exact smul_eq_zero_of_positive_column S H b hb mul div bound zero
          (by omega) hk ht.1 step
      next =>
        have vanish : HSMul.hSMul b x = 0 := by
          by_cases he : k = 0
          next =>
            rw [he] at step
            exact center step
          next =>
            apply detect step
            intro y hy
            apply adj
            rw [bound (by omega) (by omega) (mul hb hy)]
            exact right x
        rw [vanish, zero]
  next =>
    by_cases hk : 2 * p - 1 <= n + k
    next => exact bound (by omega) (by omega) (mul hs hx)
    next =>
      have vanish : x = 0 := by
        apply detect hx
        intro y hy
        rw [bound (by omega) (by omega) hy]
        exact right x
      rw [vanish, zero]
termination_by q.toNat
decreasing_by omega

end SemigroupAction
