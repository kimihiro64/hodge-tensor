/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic

/-!
# Reading a coefficient below a gap in a monic divisor

If a monic polynomial of degree d has a gap immediately below its leading
term, multiplication by a sufficiently short polynomial preserves the
coefficient just below the gap up to the top scalar. The statements
allow zero divisors in the coefficient ring. For a binomial factor
of a monomial we also track the two terms in the product rule.
-/

set_option autoImplicit false

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Only one pair of degrees contributes to the indicated coefficient. -/
theorem coeff_mul_below_gap {P Q : Polynomial R} {b k : Nat}
    (hq : Q.natDegree <= k)
    (gap : forall i : Nat, b < i -> i <= b + k -> P.coeff i = 0) :
    (P * Q).coeff (b + k) = P.coeff b * Q.coeff k := by
  rw [coeff_mul]
  refine Finset.sum_eq_single_of_mem (Prod.mk b k) (Finset.mem_antidiagonal.mpr rfl) ?_
  intro ij hij hne
  have hs := Finset.mem_antidiagonal.mp hij
  by_cases hi : b < ij.1
  case pos => rw [gap _ hi (by omega), zero_mul]
  case neg =>
    have hj : k < ij.2 := by
      by_contra hn
      apply hne
      apply Prod.ext
      case fst => change ij.1 = b; omega
      case snd => change ij.2 = k; omega
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj), mul_zero]

/-- A monic divisor recovers its coefficient at d-p from any multiple
of degree at most d+k when k<p and the intervening coefficients vanish. -/
theorem Monic.coeff_of_dvd_below_gap {P Z : Polynomial R} {d p k : Nat}
    (hm : P.Monic) (hd : P.natDegree = d) (hp : p <= d) (hk : k < p)
    (gap : forall i : Nat, d - p < i -> i < d -> P.coeff i = 0)
    (hdiv : Dvd.dvd P Z) (hz : Z.natDegree <= d + k) :
    Z.coeff (d + k - p) = P.coeff (d - p) * Z.coeff (d + k) := by
  refine Exists.elim hdiv (fun Q he => ?_)
  rw [he] at hz
  have hq : Q.natDegree <= k := by
    by_cases hzero : Q = 0
    case pos => rw [hzero, natDegree_zero]; exact Nat.zero_le _
    case neg =>
      rw [hm.natDegree_mul' hzero, hd] at hz
      omega
  have ha : P.coeff d = 1 := by rw [<- hd, hm.coeff_natDegree]
  rw [he, Nat.sub_add_comm hp,
    coeff_mul_below_gap hq (fun i hi hu => gap i hi (by omega)),
    coeff_mul_add_eq_of_natDegree_le (le_of_eq hd) hq, ha, one_mul]

/-- At the first excluded degree the coefficient can be prescribed
arbitrarily, even with top coefficient fixed to one. -/
theorem Monic.exists_multiple_at_gap_endpoint {P : Polynomial R} {d p : Nat}
    (hm : P.Monic) (hd : P.natDegree = d) (hpos : 0 < p) (hp : p <= d) (b : R) :
    Exists fun Z : Polynomial R => And (Dvd.dvd P Z)
      (And (Z.natDegree <= d + p)
        (And (Z.coeff (d + p) = 1) (Z.coeff d = b))) := by
  let c := b - P.coeff (d - p)
  have ha : P.coeff d = 1 := by rw [<- hd, hm.coeff_natDegree]
  refine Exists.intro (P * (X ^ p + C c)) (And.intro (dvd_mul_right _ _) ?_)
  constructor
  case left =>
    apply le_trans natDegree_mul_le
    rw [hd]
    exact Nat.add_le_add_left (natDegree_add_le_of_degree_le
      (natDegree_X_pow_le _) (by rw [natDegree_C]; exact Nat.zero_le _)) _
  case right =>
    rw [mul_add, coeff_add, coeff_mul_X_pow, coeff_mul_C, ha,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < d + p by omega),
      zero_mul, add_zero, coeff_add, coeff_mul_X_pow', ite_eq_left hp, coeff_mul_C,
      ha, one_mul]
    exact And.intro rfl (add_sub_cancel _ _)

/-- For a binomial factor of a monomial, the two product-rule terms
contribute opposite coefficients at every degree below the derivative
of that monomial. The binomial can have a nilpotent constant term. -/
theorem coeff_derivative_binomial_factor {P Q : Polynomial R} {c : R} {p n k : Nat}
    (hp : 0 < p) (hk : k + 1 < n) (he : P = X ^ p + C c) (hf : P * Q = X ^ n) :
    And ((derivative P * Q).coeff k = -((p : R) * c * Q.coeff (k + 1)))
      ((P * derivative Q).coeff k = (p : R) * c * Q.coeff (k + 1)) := by
  have hd : X * derivative P = C (p : R) * X ^ p := by
    rw [he, map_add, derivative_X_pow, derivative_C, add_zero, mul_left_comm,
      <- pow_succ', Nat.sub_add_cancel hp]
  have hz : (X ^ p * Q).coeff (k + 1) = -(c * Q.coeff (k + 1)) := by
    have h := congrArg (fun T : Polynomial R => T.coeff (k + 1)) hf
    rw [he, add_mul, coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_right hk.ne] at h
    exact eq_neg_of_add_eq_zero_left h
  have hleft : (derivative P * Q).coeff k = -((p : R) * c * Q.coeff (k + 1)) := by
    rw [<- coeff_X_pow_mul _ 1 k, pow_one, <- mul_assoc, hd, mul_assoc, coeff_C_mul,
      hz, mul_neg, mul_assoc]
  have hsum := congrArg (fun T : Polynomial R => (derivative T).coeff k) hf
  rw [derivative_mul, coeff_add, hleft, derivative_X_pow, coeff_C_mul_X_pow,
    ite_eq_right (show Not (k = n - 1) by omega)] at hsum
  exact And.intro hleft (neg_add_eq_zero.mp hsum).symm

/-- If the complementary polynomial has top coefficient one at d, the
weighted coefficient at d-1 depends only on the difference of the weights. -/
theorem coeff_weighted_derivative_binomial {P Q : Polynomial R} {c : R} {p d : Nat}
    (hp : 0 < p) (hd : 0 < d) (he : P = X ^ p + C c)
    (hf : P * Q = X ^ (d + p)) (hq : Q.coeff d = 1) (a b : R) :
    (C a * (derivative P * Q) + C b * (P * derivative Q)).coeff (d - 1) =
      (b - a) * ((p : R) * c) := by
  have h := coeff_derivative_binomial_factor hp
    (show d - 1 + 1 < d + p by omega) he hf
  rw [Nat.sub_add_cancel hd, hq, mul_one] at h
  rw [coeff_add, coeff_C_mul, coeff_C_mul, h.1, h.2, mul_neg, sub_mul, sub_eq_add_neg,
    add_comm]

end Polynomial
