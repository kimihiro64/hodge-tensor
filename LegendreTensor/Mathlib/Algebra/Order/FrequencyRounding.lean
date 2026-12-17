/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
# Rounding finite frequencies with one common shift

Divide a cumulative integer allocation into equal intervals. A common
shift rounds each mass to one of two consecutive integers, fixes the
total size of every sample and preserves every coordinate in the mean.
We bound the loss for a minimum of linear costs by charging only the
spread of the costs, with arbitrary fixed offsets cancelling exactly.
-/

set_option autoImplicit false

namespace FrequencyRounding

variable {J : Type*} {M N : Nat}

/-- A complete set of shifts has exactly the unrounded total. -/
theorem sum_shift_div (hM : 0 < M) (t : Nat) :
    (Finset.range M).sum (fun s => (t+s)/M) = t := by
  induction t with
  | zero =>
    apply Finset.sum_eq_zero
    intro s hs
    rw [zero_add]
    exact Nat.div_eq_of_lt (Finset.mem_range.mp hs)
  | succ t ih =>
    let f := fun s => (t+s)/M
    have eq := (Finset.sum_range_succ f M).symm.trans (Finset.sum_range_succ' f M)
    have step : f M = f 0 + 1 := by simp only [f, add_zero, Nat.add_div_right _ hM]
    have inc : (fun s => (t.succ+s)/M) = fun s => f (s+1) := by
      funext s
      unfold f
      rw [Nat.succ_add, Nat.add_succ]
    rw [inc]
    change (Finset.range M).sum f = t at ih
    rw [ih, step] at eq
    omega

/-- Rounding the increment between two consecutive prefixes. -/
def rounded (M t x s : Nat) : Nat := (t+x+s)/M - (t+s)/M

theorem rounded_add (M t x s : Nat) :
    rounded M t x s + (t+s)/M = (t+x+s)/M := by
  apply Nat.sub_add_cancel
  exact Nat.div_le_div_right (by omega)

theorem sum_rounded (hM : 0 < M) (t x : Nat) :
    (Finset.range M).sum (rounded M t x) = x := by
  have eq : (Finset.range M).sum (fun s => rounded M t x s + (t+s)/M) =
      (Finset.range M).sum (fun s => (t+x+s)/M) :=
    Finset.sum_congr rfl (fun s _ => rounded_add M t x s)
  rw [Finset.sum_add_distrib, sum_shift_div hM, sum_shift_div hM] at eq
  exact Nat.add_right_cancel (eq.trans (Nat.add_comm t x))

theorem rounded_cases (hM : 0 < M) (t x s : Nat) :
    Or (rounded M t x s = x/M) (rounded M t x s = x/M + 1) := by
  have d := rounded_add M t x s
  have lo : (t+s)/M + x/M <= (t+x+s)/M := by
    apply (Nat.le_div_iff_mul_le hM).mpr
    rw [Nat.mul_comm, Nat.mul_add]
    have a := Nat.mul_div_le (t+s) M
    have b := Nat.mul_div_le x M
    omega
  have hi : (t+x+s)/M < (t+s)/M + x/M + 2 := by
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add, Nat.mul_two]
    have a := Nat.div_add_mod (t+s) M
    have b := Nat.div_add_mod x M
    have u := Nat.mod_lt (t+s) hM
    have v := Nat.mod_lt x hM
    omega
  omega

/-- The rounding loss of one coordinate is exactly the quadratic
    remainder term. This formula includes zero mass and integral ratios. -/
theorem rounded_positive_sum (hM : 0 < M) (t x : Nat) :
    (Finset.range M).sum (fun s =>
      max ((x : Real) - M * (rounded M t x s : Real)) 0) =
        (x % M : Nat) * ((M : Real) - (x % M : Nat)) := by
  have eq : (M : Real) * (x/M : Nat) + (x%M : Nat) = (x : Real) := by
    exact_mod_cast Nat.div_add_mod x M
  have small : ((x%M : Nat) : Real) < M := Nat.cast_lt.mpr (Nat.mod_lt _ hM)
  have pos : (0 : Real) <= (x%M : Nat) := Nat.cast_nonneg _
  have term (s : Nat) :
      max ((x : Real) - M * (rounded M t x s : Real)) 0 =
      (x%M : Nat) * (((x/M : Nat) : Real) + 1 - (rounded M t x s : Real)) := by
    rcases rounded_cases hM t x s with h | h
    case inl =>
      rw [h, max_eq_left (by linarith only [eq, pos])]
      linarith only [eq]
    case inr =>
      rw [h, Nat.cast_add, Nat.cast_one, max_eq_right (by linarith only [eq, small])]
      ring
  simp only [term, <- Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, <- Nat.cast_sum, sum_rounded hM]
  apply congrArg (fun z : Real => ((x%M : Nat) : Real) * z)
  linarith only [eq]

private theorem roundFamily (M : Nat) (x : J -> Nat) (s : Finset J) :
    Exists fun t : J -> Nat => forall p : Nat, p < M ->
      s.sum (fun j => rounded M (t j) (x j) p) = (s.sum x + p)/M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Exists.intro (fun _ => 0) ?_
    intro p hp
    rw [Finset.sum_empty, Finset.sum_empty, zero_add, Nat.div_eq_of_lt hp]
  | insert j s hj ih =>
    let t := fun i => if i = j then s.sum x else ih.choose i
    refine Exists.intro t ?_
    intro p hp
    have e : s.sum (fun i => rounded M (t i) (x i) p) = (s.sum x + p)/M := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (ih.choose_spec p hp)
      intro i hi
      have ne : Not (i = j) := fun h => hj (by rw [<- h]; exact hi)
      simp only [t, ite_eq_right ne]
    rw [Finset.sum_insert hj, Finset.sum_insert hj, e, show t j = s.sum x by simp [t],
      rounded_add, add_comm (s.sum x) (x j)]

variable [Fintype J] {a : J -> Nat}

/-- Simultaneous fixed-size rounding, with an exact formula for the
    positive discrepancy of each coordinate over the complete cycle. -/
theorem exists_rounding (hM : 0 < M) (ha : Finset.univ.sum a = M) (N : Nat) :
    Exists fun b : Nat -> J -> Nat =>
      And (forall s : Nat, s < M -> Finset.univ.sum (b s) = N)
        (forall j, And ((Finset.range M).sum (fun s => b s j) = N*a j)
          ((Finset.range M).sum (fun s =>
            max ((N : Real) * a j - M * (b s j : Real)) 0) =
              ((N*a j)%M : Nat) * ((M : Real) - ((N*a j)%M : Nat)))) := by
  have e := roundFamily M (fun j => N*a j) Finset.univ
  let b := fun s j => rounded M (e.choose j) (N*a j) s
  refine Exists.intro b (And.intro ?_ ?_)
  next =>
    intro s hs
    refine (e.choose_spec s hs).trans ?_
    rw [<- Finset.mul_sum, ha, mul_comm N M, add_comm, Nat.add_mul_div_left _ _ hM,
      Nat.div_eq_of_lt hs, zero_add]
  next =>
    intro j
    refine And.intro (sum_rounded hM _ _) ?_
    simpa only [Nat.cast_mul] using rounded_positive_sum hM (e.choose j) (N*a j)

/-- The signed adjustment for one frequency vector. -/
def bill (a : J -> Nat) (c r : J -> Real) : Real :=
  Finset.univ.sum fun j => (a j : Real) * (c j - r j)

private theorem compare_row {b : J -> Nat} (ha : Finset.univ.sum a = M)
    (hb : Finset.univ.sum b = N) (c r : J -> Real) {u R : Real}
    (lo : forall j, u <= c j) (hi : forall j, c j <= u + R) :
    (N : Real) * bill a c r - (M : Real) * bill b c r <=
      Finset.univ.sum (fun j =>
        R * max ((N : Real) * a j - M * (b j : Real)) 0 -
          ((N : Real) * a j - M * (b j : Real)) * r j) := by
  let d (j) := (N : Real) * a j - M * (b j : Real)
  have total : Finset.univ.sum (fun j => d j * u) = 0 := by
    rw [<- Finset.sum_mul]
    unfold d
    rw [Finset.sum_sub_distrib, <- Finset.mul_sum, <- Finset.mul_sum, <- Nat.cast_sum,
      <- Nat.cast_sum, ha, hb, mul_comm (N : Real), sub_self, zero_mul]
  have eq : (N : Real) * bill a c r - (M : Real) * bill b c r =
      Finset.univ.sum (fun j => d j * (c j - u) - d j * r j) := by
    rw [<- sub_zero ((N : Real) * bill a c r - (M : Real) * bill b c r), <- total]
    unfold bill
    rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold d
    ring
  rw [eq]
  apply Finset.sum_le_sum
  intro j _
  have h : d j * (c j - u) <= R * max (d j) 0 := by
    rw [mul_comm R]
    exact mul_le_mul (le_max_left _ _) (by linarith only [hi j])
      (sub_nonneg.mpr (lo j)) (le_max_right _ _)
  exact sub_le_sub h le_rfl

/-- Unbiased rounding removes all fixed offsets. The cost vector and
    the starting point of its interval can vary with the rounded row. -/
theorem bound_remainders (hM : 0 < M) (ha : Finset.univ.sum a = M)
    (r : J -> Real) (t z R : Real)
    (checks : forall b : J -> Nat, Finset.univ.sum b = N ->
      Exists fun c : J -> Real => Exists fun u : Real =>
        And (forall j, u <= c j) (And (forall j, c j <= u + R)
          (And (t <= bill a c r) (bill b c r <= N*z)))) :
    (M : Real) * (N*t - M*(N*z)) <= R * Finset.univ.sum (fun j =>
      (((N*a j)%M : Nat) : Real) * ((M : Real) - ((N*a j)%M : Nat))) := by
  have e := exists_rounding hM ha N
  let b := e.choose
  let d := fun s j => (N : Real) * a j - M * (b s j : Real)
  have pay (s : Nat) (hs : Membership.mem (Finset.range M) s) :
      (N : Real)*t - M*(N*z) <=
        Finset.univ.sum (fun j => R * max (d s j) 0 - d s j * r j) := by
    have hb := e.choose_spec.1 s (Finset.mem_range.mp hs)
    have q := checks (b s) hb
    have h := q.choose_spec.choose_spec
    refine le_trans ?_ (compare_row ha hb q.choose r h.1 h.2.1)
    exact sub_le_sub (mul_le_mul_of_nonneg_left h.2.2.1 (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left h.2.2.2 (Nat.cast_nonneg M))
  have rows := Finset.sum_le_sum pay
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at rows
  refine rows.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have zero : (Finset.range M).sum (fun s => d s j) = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      <- Finset.mul_sum, <- Nat.cast_sum]
    have eq : (Finset.range M).sum (fun s => b s j) = N*a j := (e.choose_spec.2 j).1
    rw [eq, Nat.cast_mul, sub_self]
  rw [Finset.sum_sub_distrib, <- Finset.mul_sum, <- Finset.sum_mul, zero, zero_mul,
    sub_zero]
  exact congrArg (fun x => R*x) (e.choose_spec.2 j).2

/-- A bound at denominator N gives a uniform upper bound for arbitrary
    original frequencies. R is a spread of costs before subtracting r.
    Neither the size nor the spread of the offsets r enters the error. -/
theorem bound_grid (hM : 0 < M) (hN : 0 < N) (ha : Finset.univ.sum a = M)
    (r : J -> Real) (t z R : Real) (hR : 0 <= R)
    (checks : forall b : J -> Nat, Finset.univ.sum b = N ->
      Exists fun c : J -> Real => Exists fun u : Real =>
        And (forall j, u <= c j) (And (forall j, c j <= u + R)
          (And (t <= bill a c r) (bill b c r <= N*z)))) :
    t <= M * (z + R * Fintype.card J / (4 * (N : Real))) := by
  have lim (x : Real) : x * (M - x) <= (M : Real)^2 / 4 := by
    linarith only [sq_nonneg ((M : Real) - 2*x)]
  have bound := bound_remainders hM ha r t z R checks
  have est := bound.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j _ => lim (((N*a j)%M : Nat) : Real))) hR)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at est
  have m : (0 : Real) < M := Nat.cast_pos.mpr hM
  have n : (0 : Real) < N := Nat.cast_pos.mpr hN
  have p : 0 < 4 * (N : Real) := by linarith only [n]
  let err := R * Fintype.card J / (4 * (N : Real))
  have eq : R * Fintype.card J = err * (4 * N) := (div_eq_iff p.ne').mp rfl
  have hh := congrArg (fun x : Real => x * ((M : Real)^2 / 4)) eq
  change t <= M * (z + err)
  apply le_of_mul_le_mul_left _ (mul_pos m n)
  linarith only [hh, est]

end FrequencyRounding
