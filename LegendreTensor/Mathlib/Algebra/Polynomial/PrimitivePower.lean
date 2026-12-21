/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Primitive projection and equal power sums

In a commutative ring where x and y have vanishing (n+1)-st powers,
the alternating polynomial is annihilated by x+y. A multiple of it
recovers the primitive component of an even power sum. Keep all
factors integral, so the assertions make sense in every characteristic.
-/

set_option autoImplicit false

namespace PrimitivePower

variable {A : Type*} [CommRing A]

/-- Homogeneous alternating sum with final term y^n. -/
def alternating (x y : A) : Nat -> A
  | 0 => 1
  | n + 1 => y ^ (n + 1) - x * alternating x y n

/-- The two end terms that remain before truncation. -/
theorem mul_alternating (x y : A) (n : Nat) :
    (x + y) * alternating x y n = y ^ (n + 1) - (-x) ^ (n + 1) := by
  induction n with
  | zero => simp [alternating, add_comm]
  | succ n ih =>
    rw [alternating, mul_sub, mul_left_comm (x + y) x, ih,
      pow_succ y (n + 1), pow_succ (-x) (n + 1)]
    ring

/-- Reduction along the divisor x+y. -/
theorem alternating_congr (x y : A) (n : Nat) :
    Dvd.dvd (x + y) (alternating x y n - ((n : A) + 1) * y ^ n) := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    refine ih.elim fun q hq => ?_
    refine Exists.intro (-((n : A) + 1) * y ^ n - x * q) ?_
    rw [alternating, eq_add_of_sub_eq hq, Nat.cast_succ, pow_succ]
    ring

/-- Exact projection formula with the denominator cleared. -/
theorem even_projection (x y : A) {n : Nat} (hn : Even n) :
    Dvd.dvd (x + y) (((n : A) + 1) * (x ^ n + y ^ n) - 2 * alternating x y n) := by
  have hd := sub_dvd_pow_sub_pow x (-y) n
  rw [sub_neg_eq_add, hn.neg_pow] at hd
  refine hd.elim fun q hq => ?_
  refine (alternating_congr x y n).elim fun r hr => ?_
  refine Exists.intro (((n : A) + 1) * q - 2 * r) ?_
  rw [eq_add_of_sub_eq hq, eq_add_of_sub_eq hr]
  ring

private theorem end_term (x y : A) (n : Nat) :
    Dvd.dvd y (alternating x y n - (-x) ^ n) := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    refine ih.elim fun q hq => Exists.intro (y ^ n - x * q) ?_
    rw [alternating, eq_add_of_sub_eq hq, pow_succ, pow_succ]
    ring

/-- Annihilation and the full square of the retained class. -/
theorem truncated_square (x y : A) {n : Nat}
    (hx : x ^ (n + 1) = 0) (hy : y ^ (n + 1) = 0) :
    (x + y) * alternating x y n = 0 /\
    alternating x y n ^ 2 = ((n : A) + 1) * (-x) ^ n * y ^ n := by
  have h : (x + y) * alternating x y n = 0 := by
    rw [mul_alternating, hy, neg_eq_neg_one_mul x, mul_pow, hx, mul_zero, sub_zero]
  refine And.intro h ?_
  refine (alternating_congr x y n).elim fun q hq => ?_
  refine (end_term x y n).elim fun r hr => ?_
  calc
    alternating x y n ^ 2 = ((x + y) * q + ((n : A) + 1) * y ^ n) * alternating x y n :=
      by rw [pow_two, <- eq_add_of_sub_eq hq]
    _ = q * ((x + y) * alternating x y n) +
        ((n : A) + 1) * y ^ n * alternating x y n := by ring
    _ = ((n : A) + 1) * (-x) ^ n * y ^ n := by
      rw [h, eq_add_of_sub_eq hr]
      have e : y ^ n * (y * r) = 0 := by
        rw [<- mul_assoc, <- pow_succ, hy, zero_mul]
      rw [mul_zero, zero_add, mul_assoc, mul_add, e, zero_add]
      ring

/-- Both terms contribute to the pairing in even degree. -/
theorem even_pairing (x y : A) {n : Nat} (hn : Even n)
    (hx : x ^ (n + 1) = 0) (hy : y ^ (n + 1) = 0) :
    alternating x y n * (x ^ n + y ^ n) = 2 * (x ^ n * y ^ n) := by
  have van := (truncated_square x y hx hy).1
  have hd := sub_dvd_pow_sub_pow x (-y) n
  rw [sub_neg_eq_add, hn.neg_pow] at hd
  refine hd.elim fun q hq => ?_
  have he : alternating x y n * x ^ n = alternating x y n * y ^ n := by
    rw [<- sub_eq_zero, <- mul_sub, hq, <- mul_assoc, mul_comm _ (x + y), van, zero_mul]
  refine (end_term x y n).elim fun r hr => ?_
  rw [hn.neg_pow] at hr
  have ht : alternating x y n * y ^ n = x ^ n * y ^ n := by
    rw [eq_add_of_sub_eq hr, add_mul, mul_comm y r, mul_assoc,
      <- pow_succ', hy, mul_zero, zero_add]
  rw [mul_add, he, ht, two_mul]

/-- A moment after subtracting the two lists, with multiplicity. -/
def signedMoment (p q : List Int) (k : Nat) : Int :=
  (p.map fun a => a ^ k).sum - (q.map fun a => a ^ k).sum

/-- The trace of the kth powers on two axes. The lists are exponents
of the corresponding axis. -/
def trace (p q u v : List Int) (x y : A) (k : Nat) : A :=
  (signedMoment p q k : A) * x ^ k + (signedMoment u v k : A) * y ^ k

/-- Replay a single table covering all degrees through the last
possible power. The two rank corrections at zero cancel. -/
theorem trace_of_table (p q u v : List Int) (x y : A) (n : Nat) (d : Int)
    (hx : x ^ (n + 1) = 0) (hy : y ^ (n + 1) = 0)
    (table : (List.range (n + 1)).map (fun k => (signedMoment p q k, signedMoment u v k)) =
      (List.range (n + 1)).map (fun k =>
        if k = n then (d,d) else if k = 0 then ((-1 : Int),(1 : Int)) else (0,0)))
    (k : Nat) :
    trace p q u v x y k = if k = n then (d : A) * (x ^ n + y ^ n) else 0 := by
  unfold trace
  by_cases h : k < n + 1
  next =>
    have e := List.map_eq_map_iff.mp table k (List.mem_range.mpr h)
    by_cases hk : k = n
    next =>
      rw [ite_eq_left hk] at e
      rw [ite_eq_left hk, (Prod.mk.inj e).1, (Prod.mk.inj e).2, hk, mul_add]
    next =>
      rw [ite_eq_right hk] at e
      rw [ite_eq_right hk]
      by_cases hz : k = 0
      next =>
        rw [ite_eq_left hz] at e
        rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2, hz]
        simp
      next =>
        rw [ite_eq_right hz] at e
        rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
        simp
  next =>
    have hk : Not (k = n) := fun e => h (by rw [e]; exact Nat.lt_succ_self n)
    rw [ite_eq_right hk, pow_eq_zero_of_le (le_of_not_gt h) hx,
      pow_eq_zero_of_le (le_of_not_gt h) hy, mul_zero, mul_zero, add_zero]

/- The size-twelve solution of Kuosa and Chen Shuwen, as recorded
in P. Borwein, Computational Excursions in Analysis and Number Theory,
chapter 11, p. 91. Both translated lists lose one zero in total. -/

/-- Exponents on the two axes, after canceling the common trivial term. -/
def positivePowers : Prod (List Int) (List Int) :=
  let p : List Int := [151,-151,140,-140,127,-127,86,-86,61,-61,22,-22]
  ((p.map fun a => a - 22).erase 0, p.map fun a => a - 35)

/-- The opposite side of the two-axis power sum. -/
def negativePowers : Prod (List Int) (List Int) :=
  let q : List Int := [148,-148,146,-146,121,-121,94,-94,47,-47,35,-35]
  (q.map fun a => a - 22, (q.map fun a => a - 35).erase 0)

/-- The two lists each have total multiplicity 23. -/
theorem lengths :
    positivePowers.1.length + positivePowers.2.length = 23 /\
    negativePowers.1.length + negativePowers.2.length = 23 := by
  decide

/-- Every power except 12 cancels after both axes are included.
The leading coefficient is displayed before factorial normalization. -/
theorem trace_eq (x y : A) (hx : x ^ 13 = 0) (hy : y ^ 13 = 0) (k : Nat) :
    trace positivePowers.1 negativePowers.1 positivePowers.2 negativePowers.2 x y k =
      if k = 12 then
        (((Nat.factorial 12 : Int) * 1689521568855120 : Int) : A) * (x ^ 12 + y ^ 12)
      else 0 := by
  apply trace_of_table _ _ _ _ _ _ 12 _ hx hy _ k
  decide +kernel

/-- Integral pairing of the two-axis example, including the factorial. -/
theorem trace_pairing (x y : A) (hx : x ^ 13 = 0) (hy : y ^ 13 = 0) :
    alternating x y 12 *
      trace positivePowers.1 negativePowers.1 positivePowers.2 negativePowers.2 x y 12 =
    (((Nat.factorial 12 : Int) * 1689521568855120 : Int) : A) * (2 * (x ^ 12 * y ^ 12)) := by
  have hn : Even 12 := Exists.intro 6 rfl
  rw [trace_eq x y hx hy, ite_eq_left rfl, mul_left_comm, even_pairing x y hn hx hy]

end PrimitivePower
