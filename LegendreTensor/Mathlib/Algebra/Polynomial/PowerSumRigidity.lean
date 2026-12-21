/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Rigidity of multisets with affine power sums

Newton's identities recover a multiset from its cardinality and power
sums. Applied to two consecutive pairs this turns second differences
of moments into second differences of multiplicities. The latter
cannot persist for more steps than the size of the multiset.
-/

set_option autoImplicit false

namespace Multiset

open Polynomial

variable {R : Type*} [CommRing R]

/-- Newton's recursion evaluated on a multiset, including repeated values. -/
theorem mul_esymm_eq_sum_power (s : Multiset R) (k : Nat) :
    (k : R) * s.esymm k = (-1) ^ (k + 1) *
      Finset.sum ((Finset.antidiagonal k).filter (fun a => a.1 < k))
        (fun a => (-1) ^ a.1 * s.esymm a.1 * (s.map (fun x => x ^ a.2)).sum) := by
  classical
  let f : s -> R := fun x => x.fst
  have hp (i : Nat) :
      MvPolynomial.aeval f (MvPolynomial.psum s R i) = (s.map (fun x => x ^ i)).sum := by
    rw [MvPolynomial.psum, MvPolynomial.aeval_sum, Finset.sum_eq_multiset_sum]
    simp only [map_pow, MvPolynomial.aeval_X]
    exact congrArg Multiset.sum (s.map_univ (fun x => x ^ i))
  have he (i : Nat) :
      MvPolynomial.aeval f (MvPolynomial.esymm s R i) = s.esymm i := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    exact congrArg (fun t : Multiset R => t.esymm i) s.map_univ_coe
  have h := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum s R k)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, MvPolynomial.aeval_sum,
    he, hp] using h

variable [IsDomain R] [CharZero R]

/-- For multisets of size n it suffices to compare powers one through n. -/
theorem eq_of_card_eq_of_power_sum_eq {s t : Multiset R} (hc : s.card = t.card)
    (h : forall i : Nat, 0 < i -> i <= s.card ->
      (s.map (fun x => x ^ i)).sum = (t.map (fun x => x ^ i)).sum) :
    s = t := by
  have he (k : Nat) (hk : k <= s.card) : s.esymm k = t.esymm k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hz : k = 0
      case pos => rw [hz, esymm_zero, esymm_zero]
      case neg =>
        have ne : Not ((k : R) = 0) := Nat.cast_ne_zero.mpr hz
        apply sub_eq_zero.mp
        refine Or.resolve_left (mul_eq_zero.mp ?_) ne
        rw [mul_sub, sub_eq_zero, mul_esymm_eq_sum_power, mul_esymm_eq_sum_power]
        apply congrArg (fun x : R => (-1) ^ (k + 1) * x)
        refine Finset.sum_congr rfl ?_
        intro a ha
        have ht := Finset.mem_filter.mp ha
        have hs := Finset.mem_antidiagonal.mp ht.1
        rw [ih _ ht.2 (by omega), h a.2 (by omega) (by omega)]
  have hp : (s.map (fun x => X - C x)).prod = (t.map (fun x => X - C x)).prod := by
    apply Polynomial.ext
    intro k
    by_cases hk : k <= s.card
    case pos =>
      rw [prod_X_sub_C_coeff s hk, prod_X_sub_C_coeff t (hk.trans hc.le), <- hc,
        he _ (Nat.sub_le _ _)]
    case neg =>
      rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      all_goals rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega
  simpa only [roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp

/-- If the first 2r power sums have zero second differences on r+2
consecutive samples of r elements, the first two multisets agree. -/
theorem eq_of_power_sum_second_diff (s : Nat -> Multiset R) (r : Nat)
    (hc : forall n : Nat, n <= r + 1 -> (s n).card = r)
    (h : forall n i : Nat, n < r -> 0 < i -> i <= 2 * r ->
      ((s n).map (fun x => x ^ i)).sum + ((s (n + 2)).map (fun x => x ^ i)).sum =
        ((s (n + 1)).map (fun x => x ^ i)).sum +
          ((s (n + 1)).map (fun x => x ^ i)).sum) :
    s 0 = s 1 := by
  classical
  have step (n : Nat) (hn : n < r) :
      s n + s (n + 2) = s (n + 1) + s (n + 1) := by
    apply eq_of_card_eq_of_power_sum_eq
    case hc => rw [card_add, card_add, hc _ (by omega), hc _ (by omega), hc _ (by omega)]
    case h =>
      intro i hi hb
      rw [card_add, hc _ (by omega), hc _ (by omega)] at hb
      rw [map_add, map_add, sum_add, sum_add, h n i hn hi (by omega)]
  apply Multiset.ext.mpr
  intro x
  have ds (n : Nat) (hn : n < r) :
      count x (s n) + count x (s (n + 2)) =
        count x (s (n + 1)) + count x (s (n + 1)) := by
    rw [<- count_add, <- count_add, step n hn]
  have bound (n : Nat) (hn : n <= r + 1) : count x (s n) <= r :=
    (count_le_card x _).trans (hc n hn).le
  have slope (n : Nat) (hn : n <= r) :
      count x (s (n + 1)) + count x (s 0) = count x (s n) + count x (s 1) := by
    induction n with
    | zero => rw [Nat.zero_add, Nat.add_comm]
    | succ n ih =>
      change count x (s (n + 2)) + count x (s 0) = count x (s (n + 1)) + count x (s 1)
      have := ds n (by omega)
      specialize ih (by omega)
      omega
  by_contra hn
  have diverge (n : Nat) (hl : n <= r + 1) :
      And (count x (s 0) < count x (s 1) -> count x (s 0) + n <= count x (s n))
        (count x (s 1) < count x (s 0) -> count x (s n) + n <= count x (s 0)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have := slope n (by omega)
      specialize ih (by omega)
      omega
  have hdiv := diverge (r + 1) le_rfl
  have htop := bound (r + 1) le_rfl
  have := bound 0 (by omega)
  omega

end Multiset
