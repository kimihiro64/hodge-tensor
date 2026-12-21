/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weierstrass products with two cutoffs

Index a Laurent monomial by the exponents of x, y, u, in that order.
Cut off regular terms by their order at a point and terms from the
other chart by pole and twist bounds. After cutting off, the effect
of changing the lower coefficients in a cubic reduction factors
through the three multiplications by x, ux, and u^2 x.
-/

set_option autoImplicit false
noncomputable section
namespace WeierstrassProducts
open Classical

/-- Terms absorbed on either of two charts. The first chart requires
a nonnegative exponent of the base coordinate. -/
def discarded (p n m i e a : Int) : Prop :=
  (0 <= a /\ m <= i + e + a) \/
  (2 * i + 3 * e <= p /\ 4 * i + 6 * e + a <= n)

/-- The exponent shift for the companion term in a cubic reduction. -/
def shift (j k : Int) : Int := max 0 (4 * j + k - 10)

/-- A term x^j u^k with the indicated bounds has a companion
xy u^h. Whenever the latter disappears, the former disappears
as well, even after an arbitrary common Laurent shift. -/
theorem discarded_of_companion {j k : Int}
    (hj : 0 <= j) (hj' : j <= 2) (hk : 2 <= j + k) (wt : 4 * j + k <= 12) :
    0 <= shift j k /\ shift j k <= 2 /\
    forall p n m i a : Int, discarded p n m (i + 1) 1 (a + shift j k) ->
      discarded p n m (i + j) 0 (a + k) := by
  unfold shift
  refine And.intro (by omega) (And.intro (by omega) ?_)
  intro p n m i a h
  unfold discarded at h
  unfold discarded
  omega

variable {R I J : Type*} [CommSemiring R]
    (p n m : Int) (s : Finset I) (i e a : I -> Int) (w : I -> R)

/-- Evaluate a test function on the quotient by the discarded terms. -/
def readTerm (f : Int -> Int -> Int -> R) (r b c : Int) : R :=
  if discarded p n m r b c then 0 else f r b c

/-- Pair a weighted input multiplied by x u^h against any test. -/
def testX (h : Int) (f : Int -> Int -> Int -> R) : R :=
  s.sum fun t => w t * readTerm p n m f (i t + 1) (e t) (a t + h)

/-- The contribution of a single lower coefficient in the reduction
of y squared. Only labels with a previous y contribute. -/
def testLower (j k : Int) (f : Int -> Int -> Int -> R) : R :=
  s.sum fun t => w t * (if e t = 1 then readTerm p n m f (i t + j) 0 (a t + k) else 0)

/-- Reindex the test on a companion product. This equality retains
cancellation between repeated labels in the input. -/
theorem testLower_eq_testX {j k : Int}
    (hj : 0 <= j) (hj' : j <= 2) (hk : 2 <= j + k) (wt : 4 * j + k <= 12)
    (f : Int -> Int -> Int -> R) :
    testLower p n m s i e a w j k f =
      testX p n m s i e a w (shift j k) (fun r b c =>
        if b = 1 then readTerm p n m f (r - 1 + j) 0 (c - shift j k + k) else 0) := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : e t = 1
  next =>
    by_cases hd : discarded p n m (i t + 1) 1 (a t + shift j k)
    next =>
      have hh := (discarded_of_companion hj hj' hk wt).2.2 p n m (i t) (a t) hd
      simp only [he, ite_true, readTerm, hd, hh]
    next =>
      simp only [he, ite_true, readTerm, ite_eq_right hd, add_sub_cancel_right]
  next => simp only [ite_eq_right he, readTerm, ite_self]

/-- Test after multiplication by y and reduction using the monic
term x cubed and a finite weighted list of lower terms. -/
def testY (u : Finset J) (j k : J -> Int) (coeff : J -> R)
    (f : Int -> Int -> Int -> R) : R :=
  (s.sum fun t => w t * (if e t = 1 then readTerm p n m f (i t + 3) 0 (a t)
    else readTerm p n m f (i t) (e t + 1) (a t))) +
    u.sum fun l => coeff l * testLower p n m s i e a w (j l) (k l) f

/-- All coefficient choices agree on the common kernel of the three
companion multiplications, without assuming the weights vanish. -/
theorem testY_eq_of_testX_zero (u : Finset J) (j k : J -> Int)
    (admissible : forall l, Membership.mem u l -> 0 <= j l /\ j l <= 2 /\
      2 <= j l + k l /\ 4 * j l + k l <= 12)
    (kill : forall h, 0 <= h -> h <= 2 ->
      forall f : Int -> Int -> Int -> R, testX p n m s i e a w h f = 0)
    (left right : J -> R) (f : Int -> Int -> Int -> R) :
    testY p n m s i e a w u j k left f = testY p n m s i e a w u j k right f := by
  have vanish (coeff : J -> R) :
      (u.sum fun l => coeff l * testLower p n m s i e a w (j l) (k l) f) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have d := admissible l hl
    have h := discarded_of_companion d.1 d.2.1 d.2.2.1 d.2.2.2
    rw [testLower_eq_testX p n m s i e a w d.1 d.2.1 d.2.2.1 d.2.2.2,
      kill _ h.1 h.2.1, mul_zero]
  unfold testY
  rw [vanish left, vanish right]

end WeierstrassProducts
