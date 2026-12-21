/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring.Basic

/-!
# A primitive for the differential on a cubic double cover

For a cubic F with a simple root at zero in odd characteristic p = 2*h+1,
the coefficient of degree p-1 in F^h controls whether dx/y on y^2 = F(x)
has a primitive y*Q(x) of pole order at most p at infinity. We prove
the polynomial criterion by successive coefficient correction at zero.
The last two results reduce the pole on the quadratic cover by an
explicit correction in the image of the derivative.
-/

set_option autoImplicit false

namespace Polynomial

variable {K : Type*} [Field K]

/-- The coefficient of dx/y in d(y*Q) when h+1 is the inverse of two. -/
noncomputable def cubicDifferential (h : Nat) (F Q : Polynomial K) : Polynomial K :=
  C ((h : K) + 1) * derivative F * Q + F * derivative Q

/-- Multiplication by the half power turns the equation into an ordinary
polynomial derivative. -/
theorem derivative_mul_halfPower (h : Nat) (F Q : Polynomial K) :
    derivative (F ^ (h + 1) * Q) = F ^ h * cubicDifferential h F Q := by
  rw [derivative_mul, derivative_pow_succ, pow_succ]
  unfold cubicDifferential
  ring

/-- The triangular step at a simple root. -/
theorem cubicDifferential_monomial (h k : Nat) (U : Polynomial K) (a : K) :
    cubicDifferential h (X * U) (C a * X ^ k) =
      X ^ k * (C a * (C ((h : K) + 1) * derivative (X * U) + C (k : K) * U)) := by
  have hx : X * derivative (X ^ k : Polynomial K) = C (k : K) * X ^ k := by
    cases k with
    | zero => rw [pow_zero, derivative_one, mul_zero, Nat.cast_zero, map_zero, zero_mul]
    | succ j =>
      rw [derivative_X_pow_succ, Nat.cast_succ, pow_succ]
      ring
  unfold cubicDifferential
  rw [derivative_C_mul]
  conv => rhs; rw [mul_add (C a), mul_add, mul_comm (C (k : K)) U]
  rw [show X ^ k * (C a * (U * C (k : K))) =
        U * C a * (C (k : K) * X ^ k) by ring, <- hx]
  ring

/-- Successive triangular steps solve the equation up to X^h. -/
theorem exists_cubicDifferential_truncation {h : Nat} [CharP K (2 * h + 1)]
    (U : Polynomial K) (hu : Not (eval 0 U = 0)) (G : Polynomial K)
    (k : Nat) (hk : k <= h) :
    Exists fun Q : Polynomial K => And (Or (Q = 0) (Q.natDegree < k))
      (Dvd.dvd (X ^ k) (G - cubicDifferential h (X * U) Q)) := by
  induction k with
  | zero => exact Exists.intro 0 (And.intro (Or.inl rfl) (by rw [pow_zero]; exact one_dvd _))
  | succ k ih =>
    refine Exists.elim (ih (by omega)) (fun Q hQ => ?_)
    refine Exists.elim hQ.2 (fun B hB => ?_)
    let T := C ((h : K) + 1) * derivative (X * U) + C (k : K) * U
    have he : eval 0 T = ((h + 1 + k : Nat) : K) * eval 0 U := by
      unfold T
      rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_C, eval_add,
        eval_mul, eval_X, zero_mul, add_zero, eval_mul, eval_C, Nat.cast_add, Nat.cast_add,
        Nat.cast_one, add_mul ((h : K) + 1)]
    have hn : Not (((h + 1 + k : Nat) : K) = 0) :=
      fun e => Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        ((CharP.cast_eq_zero_iff K (2 * h + 1) _).mp e)
    have ht : Not (eval 0 T = 0) := by rw [he]; exact mul_ne_zero hn hu
    refine Exists.elim (isUnit_iff_ne_zero.mpr ht).exists_left_inv (fun u hu' => ?_)
    let a := eval 0 B * u
    refine Exists.intro (Q + C a * X ^ k) (And.intro (Or.inr ?_) ?_)
    case refine_1 =>
      have hq : Q.natDegree <= k := hQ.1.elim
        (fun e => by rw [e, natDegree_zero]; exact Nat.zero_le _) Nat.le_of_lt
      have hd := natDegree_C_mul_le a (X ^ k)
      rw [natDegree_X_pow] at hd
      exact Nat.lt_succ_of_le (natDegree_add_le_of_degree_le hq hd)
    case refine_2 =>
      have ht' : Dvd.dvd X (B - C a * T) := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C]
        unfold a
        rw [mul_assoc, hu', mul_one, sub_self]
      have ha : cubicDifferential h (X * U) (Q + C a * X ^ k) =
          cubicDifferential h (X * U) Q + cubicDifferential h (X * U) (C a * X ^ k) := by
        unfold cubicDifferential
        rw [derivative_add]
        ring
      rw [ha, <- sub_sub, hB, cubicDifferential_monomial, <- mul_sub, pow_succ]
      exact mul_dvd_mul_left _ ht'

/-- The potential leading term disappears because its antiderivative
would have degree twice the characteristic. -/
theorem cubicDifferential_remainder_degree {h : Nat} [CharP K (2 * h + 1)]
    {F Q G : Polynomial K} (hg : G.natDegree <= h)
    (hf : F.natDegree = 3) (hq : Q.natDegree < h) :
    (G - cubicDifferential h F Q).natDegree <= h := by
  let R := G - cubicDifferential h F Q
  let S := F ^ (h + 1) * Q
  have he : F ^ h * R = F ^ h * G - derivative S := by
    unfold S R
    rw [derivative_mul_halfPower, mul_sub]
  have hdeg : S.natDegree <= 4 * h + 2 := by
    apply le_trans natDegree_mul_le
    rw [natDegree_pow, hf]
    omega
  have hd := (natDegree_derivative_le S).trans (Nat.sub_le_sub_right hdeg 1)
  have hh : (F ^ h).natDegree = h * 3 := by rw [natDegree_pow, hf]
  have hg' : (F ^ h * G).natDegree <= h * 3 + h :=
    natDegree_mul_le.trans (Nat.add_le_add (le_of_eq hh) hg)
  by_contra hn
  have hr : Not (R = 0) := by
    intro e
    change Not (R.natDegree <= h) at hn
    rw [e, natDegree_zero] at hn
    exact hn (Nat.zero_le _)
  have hfn : Not (F = 0) := by
    intro e
    rw [e, natDegree_zero] at hf
    omega
  have hp := mul_ne_zero (pow_ne_zero h hfn) hr
  have hm := natDegree_mul (pow_ne_zero h hfn) hr
  have hu := natDegree_sub_le (F ^ h * G) (derivative S)
  rw [<- he] at hu
  have ht : (F ^ h * R).natDegree = 4 * h + 1 := by
    change Not (R.natDegree <= h) at hn
    omega
  have hv : (((4 * h + 1 : Nat) : K) + 1) = 0 := by
    rw [<- Nat.cast_succ, show (4 * h + 1).succ = 2 * (2 * h + 1) by omega,
      Nat.cast_mul, CharP.cast_eq_zero K (2 * h + 1), mul_zero]
  apply (leadingCoeff_ne_zero.mpr hp)
  rw [<- coeff_natDegree, ht, he, coeff_sub, coeff_derivative, hv, mul_zero, sub_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- In characteristic 2*h+1 the central coefficient of G times the half power
is the only obstruction to the bounded polynomial primitive. -/
theorem cubicDifferential_image_iff {h : Nat} [CharP K (2 * h + 1)] (hh : 0 < h)
    (U : Polynomial K) (hu : Not (eval 0 U = 0)) (hf : (X * U).natDegree = 3)
    (G : Polynomial K) (hg : G.natDegree <= h) :
    (Exists fun Q : Polynomial K => And (Q.natDegree < h)
      (cubicDifferential h (X * U) Q = G)) <->
      ((X * U) ^ h * G).coeff (2 * h) = 0 := by
  let F := X * U
  have vanish (Q : Polynomial K) : (derivative (F ^ (h + 1) * Q)).coeff (2 * h) = 0 := by
    rw [coeff_derivative, <- Nat.cast_succ, CharP.cast_eq_zero K (2 * h + 1), mul_zero]
  constructor
  case mp =>
    intro hex
    refine Exists.elim hex (fun Q hQ => ?_)
    have e := vanish Q
    unfold F at e
    rwa [derivative_mul_halfPower, hQ.2] at e
  case mpr =>
    intro hc
    refine Exists.elim (exists_cubicDifferential_truncation U hu G h (le_refl _))
      (fun Q hQ => ?_)
    have hdeg : Q.natDegree < h := hQ.1.elim
      (fun e => by rw [e, natDegree_zero]; exact hh) id
    refine Exists.intro Q (And.intro hdeg ?_)
    let R := G - cubicDifferential h F Q
    have he : F ^ h * R = F ^ h * G - derivative (F ^ (h + 1) * Q) := by
      unfold R
      rw [derivative_mul_halfPower, mul_sub]
    have hcoeff : (F ^ h * R).coeff (2 * h) = 0 := by
      rw [he, coeff_sub, vanish, sub_zero]
      exact hc
    refine Exists.elim hQ.2 (fun B hb => ?_)
    change R = X ^ h * B at hb
    have hprod : F ^ h * R = X ^ (2 * h) * (U ^ h * B) := by
      unfold F
      rw [hb, mul_pow, two_mul, pow_add]
      ring
    rw [hprod, coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      coeff_zero_eq_eval_zero, eval_mul, eval_pow] at hcoeff
    have hb0 := (mul_eq_zero.mp hcoeff).resolve_left (pow_ne_zero h hu)
    have hbd : Dvd.dvd X B := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero, hb0])
    have hd : Dvd.dvd (X ^ (h + 1)) R := by
      rw [hb, pow_succ]
      exact mul_dvd_mul_left _ hbd
    have hz : R = 0 := by
      by_contra hn
      have hle := natDegree_le_of_dvd hd hn
      rw [natDegree_X_pow] at hle
      exact Nat.not_succ_le_self h
        (hle.trans (cubicDifferential_remainder_degree hg hf hdeg))
    exact (sub_eq_zero.mp hz).symm

/-- In characteristic 2*h+1 the central coefficient of the half power
is the only obstruction to the bounded polynomial primitive. -/
theorem cubicDifferential_exists_iff {h : Nat} [CharP K (2 * h + 1)] (hh : 0 < h)
    (U : Polynomial K) (hu : Not (eval 0 U = 0)) (hf : (X * U).natDegree = 3) :
    (Exists fun Q : Polynomial K => And (Q.natDegree < h)
      (cubicDifferential h (X * U) Q = 1)) <->
      ((X * U) ^ h).coeff (2 * h) = 0 := by
  simpa only [mul_one] using
    cubicDifferential_image_iff hh U hu hf 1 (by rw [natDegree_one]; exact Nat.zero_le _)

/-- Specialization to the Legendre family. The coefficient test is
valid over the given field, with no extraction of roots of scalars. -/
theorem legendre_cubic_primitive_iff {h : Nat} [CharP K (2 * h + 1)] (hh : 0 < h)
    (t : K) (ht : Not (t = 0)) :
    let F := X * ((X - C (1 : K)) * (X - C t))
    (Exists fun Q : Polynomial K => And (Q.natDegree < h)
      (2 * F * derivative Q + derivative F * Q = 2)) <->
      (F ^ h).coeff (2 * h) = 0 := by
  intro F
  let U := (X - C (1 : K)) * (X - C t)
  have hu : Not (eval 0 U = 0) := by
    unfold U
    rw [eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, zero_sub, zero_sub,
      neg_mul_neg, one_mul]
    exact ht
  have hf : (X * U).natDegree = 3 := by
    unfold U
    rw [natDegree_mul X_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      natDegree_X, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have ht2 : 2 * C ((h : K) + 1) = (1 : Polynomial K) := by
    have hz := CharP.cast_eq_zero K (2 * h + 1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hz
    calc
      _ = C ((2 : K) * ((h : K) + 1)) := by rw [_root_.map_mul, map_ofNat]
      _ = 1 := by rw [show (2 : K) * ((h : K) + 1) = 2 * h + 1 + 1 by ring, hz,
                      zero_add, map_one]
  have he (Q : Polynomial K) :
      2 * F * derivative Q + derivative F * Q = 2 * cubicDifferential h F Q := by
    unfold cubicDifferential
    rw [mul_add, <- mul_assoc 2 _ Q, <- mul_assoc 2 (C _) (derivative F), ht2]
    ring
  rw [<- cubicDifferential_exists_iff hh U hu hf]
  change _ <-> (Exists fun Q : Polynomial K => And (Q.natDegree < h)
    (cubicDifferential h F Q = 1))
  constructor
  case mp =>
    intro hq
    refine Exists.elim hq (fun Q hQ => Exists.intro Q (And.intro hQ.1 ?_))
    calc
      _ = (2 * C ((h : K) + 1)) * cubicDifferential h F Q := by rw [ht2, one_mul]
      _ = C ((h : K) + 1) * (2 * cubicDifferential h F Q) := by ring
      _ = 1 := by rw [<- he, hQ.2, mul_comm, ht2]
  case mpr =>
    intro hq
    refine Exists.elim hq (fun Q hQ => Exists.intro Q (And.intro hQ.1 ?_))
    rw [he, hQ.2, mul_one]

/-- A three-term recurrence for the obstruction. Two consecutive zero
moments force the next one until the final coefficient is reached. -/
theorem legendre_moment_step {h : Nat} [CharP K (2 * h + 1)] (t : K)
    (j : Nat) (hj : j + 2 <= h) :
    let F := X * ((X - C (1 : K)) * (X - C t))
    let M := fun n : Nat => (F ^ h * X ^ n).coeff (2 * h)
    M j = 0 -> M (j + 1) = 0 -> M (j + 2) = 0 := by
  intro F M hu hv
  let a : K := ((h : K) + 1) * 3 + j
  let b : K := (((h : K) + 1) * 2 + j) * (1 + t)
  let c : K := ((h : K) + 1 + j) * t
  have hn : Not (a = 0) := by
    have hz := CharP.cast_eq_zero K (2 * h + 1)
    have hk : a = ((h + 2 + j : Nat) : K) := by
      unfold a
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hz
      calc
        _ = 2 * (h : K) + 1 + (h + 2 + j) := by ring
        _ = _ := by rw [hz, zero_add]
    rw [hk, CharP.cast_eq_zero_iff K (2 * h + 1)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have he : F ^ h * cubicDifferential h F (X ^ j) =
      C a * (F ^ h * X ^ (j + 2)) - C b * (F ^ h * X ^ (j + 1)) +
        C c * (F ^ h * X ^ j) := by
    have hm := cubicDifferential_monomial h j ((X - C (1 : K)) * (X - C t)) 1
    rw [map_one, one_mul, one_mul] at hm
    unfold F
    rw [map_one, hm]
    unfold a b c
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_C, derivative_X,
      _root_.map_mul,
      _root_.map_add, map_ofNat, map_one, pow_add, pow_one]
    ring
  have hz : (derivative (F ^ (h + 1) * X ^ j)).coeff (2 * h) = 0 := by
    rw [coeff_derivative, <- Nat.cast_succ, CharP.cast_eq_zero K (2 * h + 1), mul_zero]
  rw [derivative_mul_halfPower, he, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul,
    coeff_C_mul] at hz
  change a * M (j + 2) - b * M (j + 1) + c * M j = 0 at hz
  rw [hu, hv, mul_zero, mul_zero, sub_zero, add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

/-- The two obstruction coefficients of the Legendre cubic cannot
vanish simultaneously, also in characteristic three. -/
theorem legendre_moments_not_both_zero {h : Nat} [CharP K (2 * h + 1)] (hh : 0 < h)
    (t : K) (ht : Not (t = 0)) :
    let F := X * ((X - C (1 : K)) * (X - C t))
    (F ^ h).coeff (2 * h) = 0 -> Not ((F ^ h * X).coeff (2 * h) = 0) := by
  intro F ha hb
  let M := fun n : Nat => (F ^ h * X ^ n).coeff (2 * h)
  have hz (j : Nat) (hj : j < h) : And (M j = 0) (M (j + 1) = 0) := by
    induction j with
    | zero =>
      unfold M
      rw [pow_zero, mul_one, pow_one]
      exact And.intro ha hb
    | succ j ih =>
      have pair := ih (by omega)
      exact And.intro pair.2 (legendre_moment_step t j hj pair.1 pair.2)
  have he := (hz (h - 1) (by omega)).2
  let U := (X - C (1 : K)) * (X - C t)
  have hu : eval 0 U = t := by
    unfold U
    rw [eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, zero_sub, zero_sub,
      neg_mul_neg, one_mul]
  have hp : F ^ h * X ^ h = X ^ (2 * h) * U ^ h := by
    change (X * U) ^ h * X ^ h = _
    rw [mul_pow, two_mul, pow_add]
    ring
  unfold M at he
  rw [Nat.sub_add_cancel hh, hp, coeff_X_pow_mul', ite_eq_left (le_refl _),
    Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow, hu] at he
  exact pow_ne_zero h ht he

/-- For an affine right hand side, the full image condition is a
single linear equation in its two coefficients. -/
theorem legendre_affine_image_iff {h : Nat} [CharP K (2 * h + 1)] (hh : 0 < h)
    (t : K) (ht : Not (t = 0)) (a b : K) :
    let F := X * ((X - C (1 : K)) * (X - C t))
    (Exists fun Q : Polynomial K => And (Q.natDegree < h)
      (cubicDifferential h F Q = C a + C b * X)) <->
      a * (F ^ h).coeff (2 * h) + b * (F ^ h * X).coeff (2 * h) = 0 := by
  intro F
  let U := (X - C (1 : K)) * (X - C t)
  have hu : Not (eval 0 U = 0) := by
    unfold U
    rw [eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, zero_sub, zero_sub,
      neg_mul_neg, one_mul]
    exact ht
  have hf : (X * U).natDegree = 3 := by
    unfold U
    rw [natDegree_mul X_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      natDegree_X, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hg : (C a + C b * X).natDegree <= h := by
    apply natDegree_add_le_of_degree_le
    case hp => rw [natDegree_C]; exact Nat.zero_le _
    case hq => exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; exact hh)
  have eq : F ^ h * (C a + C b * X) = C a * F ^ h + C b * (F ^ h * X) := by ring
  refine (cubicDifferential_image_iff hh U hu hf _ hg).trans ?_
  change ((F ^ h * (C a + C b * X)).coeff (2 * h) = 0) <-> _
  rw [eq, coeff_add, coeff_C_mul, coeff_C_mul]

/-- A single primitive for the two moment weights with a nonzero
right hand side. Both weights are computed from the same cubic. -/
theorem legendre_joint_primitive {h : Nat} [CharP K (2 * h + 1)] (hh : 0 < h)
    (t : K) (ht : Not (t = 0)) :
    let F := X * ((X - C (1 : K)) * (X - C t))
    let H := (F ^ h).coeff (2 * h)
    let J := (F ^ h * X).coeff (2 * h)
    And (Not (C H * X - C J = 0))
      (Exists fun Q : Polynomial K => And (Q.natDegree < h)
        (cubicDifferential h F Q = C H * X - C J)) := by
  intro F H J
  constructor
  case left =>
    intro he
    have hj := congrArg (eval 0) he
    rw [eval_sub, eval_mul, eval_X, mul_zero, eval_C, eval_zero, zero_sub,
      neg_eq_zero] at hj
    have hn := congrArg (eval 1) he
    rw [eval_sub, eval_mul, eval_X, mul_one, eval_C, eval_C, eval_zero, hj, sub_zero] at hn
    exact legendre_moments_not_both_zero hh t ht hn hj
  case right =>
    rw [show C H * X - C J = C (-J) + C H * X by rw [map_neg]; ring]
    exact (legendre_affine_image_iff hh t ht (-J) H).mpr
      (show -J * H + H * J = 0 by ring)

/-- In odd characteristic the quadratic denominator has a geometric
expansion with just one summand of exponent p-1. -/
theorem quadratic_pole_expansion {p : Nat} [CharP K p] [Fact p.Prime]
    (A : K) :
    (X ^ 2 - C A) ^ (p - 1) =
      Finset.sum (Finset.range p)
        (fun k => C (A ^ (p - 1 - k)) * X ^ (2 * k)) := by
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have hn := X_pow_sub_C_ne_zero (show 0 < 2 by decide) A
  refine Or.resolve_right ((mul_eq_mul_left_iff (a := X ^ 2 - C A)).mp ?_) hn
  rw [<- pow_succ', Nat.sub_add_cancel hpos, sub_pow_char, Finset.mul_sum]
  let term (k : Nat) := C (A ^ (p - k)) * X ^ (2 * k)
  have ht (k : Nat) (hk : k < p) :
      (X ^ 2 - C A) * (C (A ^ (p - 1 - k)) * X ^ (2 * k)) = term (k + 1) - term k := by
    unfold term
    rw [show p - (k + 1) = p - 1 - k by omega,
        show p - k = (p - 1 - k) + 1 by omega, pow_succ A, _root_.map_mul, mul_add, pow_add]
    ring
  have eq : Finset.sum (Finset.range p)
      (fun k => (X ^ 2 - C A) * (C (A ^ (p - 1 - k)) * X ^ (2 * k))) =
      Finset.sum (Finset.range p) (fun k => term (k + 1) - term k) :=
    Finset.sum_congr rfl (fun k hk => ht k (Finset.mem_range.mp hk))
  rw [eq, Finset.sum_range_sub]
  unfold term
  rw [Nat.sub_self, pow_zero, map_one, one_mul, Nat.sub_zero, Nat.mul_zero, pow_zero, mul_one,
    _root_.map_pow, pow_mul]

/-- Clearing the common p-th power denominator, the single term with
degree p-1 and the simple quadratic pole differ by a derivative.
The formula works for arbitrary A, including zero. -/
theorem quadratic_pole_reduction {h : Nat} [CharP K (2 * h + 1)]
    [Fact (Nat.Prime (2 * h + 1))] (A : K) :
    Exists fun B : Polynomial K =>
      (X ^ 2 - C A) ^ (2 * h) = derivative B + C (A ^ h) * X ^ (2 * h) := by
  let S := Finset.range (2 * h + 1)
  let f (k : Nat) := C (A ^ (2 * h - k)) * X ^ (2 * k)
  have hx (k : Nat) (hk : Membership.mem (S.erase h) k) :
      Exists fun B : Polynomial K => derivative B = f k := by
    have he := Finset.mem_erase.mp hk
    have hlt : k < 2 * h + 1 := Finset.mem_range.mp he.2
    have hn : Not (Dvd.dvd (2 * h + 1) (2 * k + 1)) := by
      intro hd
      have hlo := Nat.le_of_dvd (by omega) hd
      have hu := Nat.dvd_sub hd (dvd_refl _)
      by_cases ha : k = h
      case pos => exact he.1 ha
      case neg => exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hu
    have hunit := isUnit_iff_ne_zero.mpr
      (mt (CharP.cast_eq_zero_iff K (2 * h + 1) (2 * k + 1)).mp hn)
    refine Exists.elim hunit.exists_left_inv (fun u hu => ?_)
    refine Exists.intro (C (A ^ (2 * h - k) * u) * X ^ (2 * k + 1)) ?_
    unfold f
    rw [derivative_C_mul_X_pow, mul_assoc, hu, mul_one, Nat.add_sub_cancel]
  have hs : Exists fun B : Polynomial K => derivative B = Finset.sum (S.erase h) f := by
    suffices hall : forall T : Finset Nat, (forall k, Membership.mem T k ->
        Exists fun B : Polynomial K => derivative B = f k) ->
        Exists fun B : Polynomial K => derivative B = Finset.sum T f from hall _ hx
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact Exists.intro 0 (by rw [derivative_zero, Finset.sum_empty])
    | insert a T ha ih =>
      intro hh
      refine Exists.elim (hh a (Finset.mem_insert_self _ _)) (fun B hb => ?_)
      refine Exists.elim (ih (fun k hk => hh k (Finset.mem_insert_of_mem hk)))
        (fun D hd => Exists.intro (B + D) ?_)
      rw [derivative_add, hb, hd, Finset.sum_insert ha]
  refine Exists.elim hs (fun B hb => Exists.intro B ?_)
  have he := quadratic_pole_expansion (p := 2 * h + 1) A
  rw [Nat.add_sub_cancel] at he
  have hk : Membership.mem S h := Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_erase_add S f hk
  rw [<- hb] at hsum
  have hf : f h = C (A ^ h) * X ^ (2 * h) := by
    unfold f
    rw [show 2 * h - h = h by omega]
  rw [hf] at hsum
  exact he.trans hsum.symm

end Polynomial
