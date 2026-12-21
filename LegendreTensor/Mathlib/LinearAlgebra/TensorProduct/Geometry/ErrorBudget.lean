/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ErrorOrder

/-!
# Exact gates for norm and divisibility budgets

Use a relative norm e, a denominator exponent B and a congruence
exponent Q. Rational caps and positivity of the remaining mass
reduce to power and product comparisons, including equality.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.WeightedCut

universe u v w

open Classes

/-- The norm charge in bits. -/
def normCharge (e : Real) : Real := Real.log (1 + 3 * e) / Real.log 2

/-- The fraction of lattice precision used for denominators. -/
def precisionCharge (B Q : Nat) : Real := (B : Real) / ((B : Real) + (Q : Real))

/-- Remaining mass first, followed by the two error charges. -/
def errorTriple (a b : Real) (i : Fin 3) : Real :=
  if i = 0 then 1 - a - b else if i = 1 then a else b

/-- Budget before passing to conservative estimates. -/
def sourceBudget (e : Real) (B Q : Nat) : Fin 3 -> Real :=
  errorTriple (normCharge e) (precisionCharge B Q)

variable {e : Real} {B Q : Nat}

/-- Valid triples have precisely the stated strict error threshold. -/
theorem triple_valid_iff (a b : Real) : ValidBudget (errorTriple a b) <->
    And (0 <= a) (And (0 <= b) (a + b < 1)) := by
  constructor
  next =>
    intro h
    have ha := h.1.1 1
    have hb := h.1.1 2
    have hm := h.2
    change 0 <= a at ha
    change 0 <= b at hb
    change 0 < 1 - a - b at hm
    exact And.intro ha (And.intro hb (by linarith))
  next =>
    intro h
    have good : 0 < 1 - a - b := by linarith [h.2.2]
    refine And.intro (And.intro (fun i => ?_) ?_) ?_
    next =>
      unfold errorTriple
      split
      next => exact good.le
      next =>
        split
        next => exact h.1
        next => exact h.2.1
    next => rw [Fin.sum_univ_three]; simp [errorTriple]; ring
    next => simpa [errorTriple] using good

private theorem log_two_mul (e : Real) :
    normCharge e * Real.log 2 = Real.log (1 + 3 * e) :=
  div_mul_cancel_of_imp (fun h => ((Real.log_pos one_lt_two).ne' h).elim)

private theorem norm_pow (e : Real) (n : Nat) :
    normCharge e * (n : Real) * Real.log 2 = Real.log ((1 + 3 * e) ^ n) := by
  rw [Real.log_pow, mul_comm (normCharge e), mul_assoc, log_two_mul]

/-- A rational norm cap can be tested by an exact power inequality. -/
theorem norm_cap_iff (he : 0 <= e) (p q : Nat) :
    normCharge e * (q : Real) <= (p : Real) <->
      (1 + 3 * e) ^ q <= (2 : Real) ^ p := by
  have h := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  rw [<- Real.log_le_log_iff (pow_pos (by linarith : 0 < 1 + 3 * e) q)
    (pow_pos (by norm_num : (0 : Real) < 2) p), <- norm_pow, Real.log_pow]
  exact Iff.intro (fun t => mul_le_mul_of_nonneg_right t h.le)
    (fun t => le_of_mul_le_mul_right t h)

private theorem prec_pos (hq : 0 < Q) (B : Nat) : 0 < (B : Real) + Q :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr hq)

private theorem prec_mul (hq : 0 < Q) (B : Nat) :
    precisionCharge B Q * ((B : Real) + Q) = B :=
  div_mul_cancel_of_imp (fun h => ((prec_pos hq B).ne' h).elim)

/-- Strict admissibility of the original error data. -/
theorem remaining_pos_iff (he : 0 <= e) (hq : 0 < Q) (B : Nat) :
    0 < sourceBudget e B Q 0 <-> (1 + 3 * e) ^ (B + Q) < (2 : Real) ^ Q := by
  have h := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  have ep : 0 < 1 + 3 * e := by linarith
  rw [<- Real.log_lt_log_iff (pow_pos ep (B + Q)) (pow_pos zero_lt_two Q),
    <- norm_pow, Real.log_pow, Nat.cast_add]
  have eq : 0 < sourceBudget e B Q 0 <->
      normCharge e * ((B : Real) + Q) < (Q : Real) := by
    have pos := prec_pos hq B
    simp only [sourceBudget, errorTriple, ite_true]
    constructor
    next =>
      intro good
      linarith only [mul_pos good pos, prec_mul hq B]
    next =>
      intro good
      apply pos_of_mul_pos_left _ pos.le
      linarith only [prec_mul hq B, good]
  rw [eq]
  exact Iff.intro (fun t => mul_lt_mul_of_pos_right t h)
    (fun t => lt_of_mul_lt_mul_right t h.le)

/-- Positive remaining mass is the only additional validity condition
when both physical input errors have their stipulated signs. -/
theorem source_valid_iff (he : 0 <= e) (hq : 0 < Q) (B : Nat) :
    ValidBudget (sourceBudget e B Q) <->
      (1 + 3 * e) ^ (B + Q) < (2 : Real) ^ Q := by
  rw [<- remaining_pos_iff he hq]
  refine Iff.intro (fun h => h.2) (fun h => ?_)
  have hn : 0 <= normCharge e :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
  have hp : 0 <= precisionCharge B Q := div_nonneg (Nat.cast_nonneg _) (prec_pos hq B).le
  simp only [sourceBudget, errorTriple, ite_true] at h
  exact (triple_valid_iff _ _).mpr (And.intro hn (And.intro hp (by linarith)))

/-- A nonnegative integer certificate, normalized to total mass one. -/
def countBudget (h : Fin 3 -> Nat) (i : Fin 3) : Real :=
  (h i : Real) / ((h 0 : Real) + h 1 + h 2)

variable {h : Fin 3 -> Nat}

private theorem total_pos (hh : 0 < h 0) : 0 < (h 0 : Real) + h 1 + h 2 :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hh)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem count_mul (hh : 0 < h 0) (i : Fin 3) :
    countBudget h i * ((h 0 : Real) + h 1 + h 2) = h i :=
  div_mul_cancel_of_imp (fun a => ((total_pos hh).ne' a).elim)

/-- A positive mandatory count permits arbitrary natural error counts. -/
theorem count_valid (hh : 0 < h 0) : ValidBudget (countBudget h) := by
  have p := total_pos hh
  refine And.intro (And.intro (fun i => div_nonneg (Nat.cast_nonneg _) p.le) ?_)
    (div_pos (Nat.cast_pos.mpr hh) p)
  rw [Fin.sum_univ_three]
  unfold countBudget
  rw [<- add_div, <- add_div]
  exact div_self p.ne'

/-- The two order checks expressed using the unnormalized counts. -/
theorem count_order_iff (hh : 0 < h 0) (c : Fin 3 -> Real) :
    ErrorOrder c (countBudget h) <->
      And ((h 0 : Real) * c 1 <= c 0 * h 1) ((h 0 : Real) * c 2 <= c 0 * h 2) := by
  have eq (i : Fin 3) :
      countBudget h 0 * c i <= c 0 * countBudget h i <->
        (h 0 : Real) * c i <= c 0 * h i := by
    have q := total_pos hh
    have e (x y : Real) : x <= y <->
        x * ((h 0 : Real) + h 1 + h 2) <= y * ((h 0 : Real) + h 1 + h 2) :=
      Iff.intro (fun l => mul_le_mul_of_nonneg_right l q.le)
        (fun l => le_of_mul_le_mul_right l q)
    rw [e, mul_assoc, mul_assoc, mul_comm (c i), <- mul_assoc, count_mul hh, count_mul hh]
  constructor
  next => exact fun o => And.intro ((eq 1).mp (o 1)) ((eq 2).mp (o 2))
  next =>
    intro r i
    have split : Or (i = 0) (Or (i = 1) (i = 2)) := by omega
    rcases split with hi | hi | hi
    next => rw [hi, mul_comm]
    next => rw [hi]; exact (eq 1).mpr r.1
    next => rw [hi]; exact (eq 2).mpr r.2

/-- Extra bits on the left account for denominator loss in a joint comparison. -/
theorem norm_shift_iff (he : 0 <= e) (p q r : Nat) :
    normCharge e * (q : Real) + r <= (p : Real) <->
      (1 + 3 * e) ^ q * 2 ^ r <= (2 : Real) ^ p := by
  have h := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  have ep : 0 < (1 + 3 * e) ^ q := pow_pos (by linarith) q
  have rp : (0 : Real) < 2 ^ r := pow_pos zero_lt_two r
  rw [<- Real.log_le_log_iff (mul_pos ep rp) (pow_pos zero_lt_two p),
    Real.log_mul ep.ne' rp.ne', <- norm_pow, Real.log_pow, Real.log_pow, <- add_mul]
  exact Iff.intro (fun t => mul_le_mul_of_nonneg_right t h.le)
    (fun t => le_of_mul_le_mul_right t h)

/-- A sharp test for a rational budget to cover the physical budget.
The two powers test the normalized coordinates together. The test does
not round either logarithm separately. -/
theorem source_count_iff (he : 0 <= e) (hq : 0 < Q) (B : Nat) (hh : 0 < h 0) :
    ErrorOrder (sourceBudget e B Q) (countBudget h) <->
      And ((1 + 3 * e) ^ ((h 0 + h 1) * (B + Q)) <= (2 : Real) ^ (h 1 * Q))
        ((1 + 3 * e) ^ (h 2 * (B + Q)) * 2 ^ (h 0 * B) <= (2 : Real) ^ (h 2 * Q)) := by
  rw [count_order_iff hh, <- norm_cap_iff he, <- norm_shift_iff he]
  change And ((h 0 : Real) * normCharge e <=
      (1 - normCharge e - precisionCharge B Q) * h 1)
    ((h 0 : Real) * precisionCharge B Q <=
      (1 - normCharge e - precisionCharge B Q) * h 2) <-> _
  simp only [Nat.cast_mul, Nat.cast_add]
  have pos := prec_pos hq B
  have eq (x y : Real) : x <= y <->
      x * ((B : Real) + Q) <= y * ((B : Real) + Q) :=
    Iff.intro (fun l => mul_le_mul_of_nonneg_right l pos.le)
      (fun l => le_of_mul_le_mul_right l pos)
  have mul (i : Fin 3) := congrArg (fun x : Real => x * h i) (prec_mul hq B)
  apply and_congr
  next => rw [eq]; constructor <;> intro r <;> linarith only [r, mul 1]
  next => rw [eq]; constructor <;> intro r <;> linarith only [r, mul 0, mul 2]

/-- A ratio of actual finite Frobenius norms. A nonzero denominator
is required when interpreting the error. -/
def relativeNorm {I : Type*} [Fintype I] (y l : I -> Real) : Real :=
  Real.sqrt (Finset.univ.sum fun i => (l i) ^ 2) /
    Real.sqrt (Finset.univ.sum fun i => (y i) ^ 2)

/-- Squared norm ratios suffice for the power tests. -/
theorem relativeNorm_sqRatio {I : Type*} [Fintype I] (y l : I -> Real) :
    relativeNorm y l = Real.sqrt
      ((Finset.univ.sum fun i => (l i) ^ 2) / Finset.univ.sum fun i => (y i) ^ 2) := by
  have nn : 0 <= Finset.univ.sum fun i => (l i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [relativeNorm, Real.sqrt_div nn]

/-- Any certified upper bound on squared error suffices. -/
theorem relativeNorm_le {I : Type*} [Fintype I] {y l : I -> Real}
    (hy : 0 < Finset.univ.sum fun i => (y i) ^ 2) {r : Real}
    (hl : (Finset.univ.sum fun i => (l i) ^ 2) <= r * Finset.univ.sum fun i => (y i) ^ 2) :
    relativeNorm y l <= Real.sqrt r := by
  rw [relativeNorm_sqRatio]
  apply Real.sqrt_le_sqrt
  apply le_of_mul_le_mul_right _ hy
  rwa [div_mul_cancel_of_imp (fun a => (hy.ne' a).elim)]

/-- Increasing the norm error, with the exponents fixed, produces a
conservative budget whenever the upper remaining mass is still positive. -/
theorem source_norm_mono {f : Real} (he : 0 <= e) (hf : e <= f) (hq : 0 < Q)
    (ok : (1 + 3 * f) ^ (B + Q) < (2 : Real) ^ Q) :
    And (ValidBudget (sourceBudget e B Q))
      (ErrorOrder (sourceBudget e B Q) (sourceBudget f B Q)) := by
  have p := he.trans hf
  have hd := (source_valid_iff p hq B).mpr ok
  have h : normCharge e <= normCharge f :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) (by linarith)) (Real.log_pos one_lt_two).le
  have v := (triple_valid_iff _ _).mp hd
  have hc : ValidBudget (sourceBudget e B Q) := (triple_valid_iff _ _).mpr
    (And.intro (div_nonneg (Real.log_nonneg (by linarith : 1 <= 1 + 3 * e))
      (Real.log_pos one_lt_two).le)
      (And.intro v.2.1 ((add_le_add_left h _).trans_lt v.2.2)))
  exact And.intro hc (errorOrder_of_bounds hc hd h le_rfl)

/-- For a lower certificate the same power tests run in the opposite
direction. It can exclude a gain even though an upper certificate
alone would be inconclusive. -/
theorem count_source_of_powers (he : 0 <= e) (hq : 0 < Q) (hh : 0 < h 0)
    (a : (2 : Real) ^ (h 1 * Q) <= (1 + 3 * e) ^ ((h 0 + h 1) * (B + Q)))
    (b : (2 : Real) ^ (h 2 * Q) <= (1 + 3 * e) ^ (h 2 * (B + Q)) * 2 ^ (h 0 * B)) :
    ErrorOrder (countBudget h) (sourceBudget e B Q) := by
  have le (p q r : Nat) (hpow : (2 : Real) ^ p <= (1 + 3 * e) ^ q * 2 ^ r) :
      (p : Real) <= normCharge e * q + r := by
    have ep : 0 < (1 + 3 * e) ^ q := pow_pos (by linarith) q
    have rp : (0 : Real) < 2 ^ r := pow_pos zero_lt_two r
    have e1 := Real.log_le_log (pow_pos zero_lt_two p) hpow
    rw [Real.log_mul ep.ne' rp.ne', <- norm_pow, Real.log_pow, Real.log_pow, <- add_mul] at e1
    exact le_of_mul_le_mul_right e1 (Real.log_pos one_lt_two)
  have l := le (h 1 * Q) ((h 0 + h 1) * (B + Q)) 0 (by simpa using a)
  have g := le _ _ _ b
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_zero] at l g
  have mul (i : Fin 3) := congrArg (fun x : Real => x * h i) (prec_mul hq B)
  intro i
  apply le_of_mul_le_mul_right _ (total_pos hh)
  rw [mul_assoc, mul_comm (countBudget h 0), mul_assoc (sourceBudget e B Q i),
    count_mul hh, count_mul hh]
  apply le_of_mul_le_mul_right _ (prec_pos hq B)
  have split : Or (i = 0) (Or (i = 1) (i = 2)) := by omega
  rcases split with hi | hi | hi
  next => rw [hi]
  next =>
    rw [hi]
    change (1 - normCharge e - precisionCharge B Q) * (h 1 : Real) * _ <=
      normCharge e * (h 0 : Real) * _
    linarith only [l, mul 1]
  next =>
    rw [hi]
    change (1 - normCharge e - precisionCharge B Q) * (h 2 : Real) * _ <=
      precisionCharge B Q * (h 0 : Real) * _
    linarith only [g, mul 0, mul 2]

end TensorGeometry.WeightedCut

end
