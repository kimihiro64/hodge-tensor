/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepTail

/-!
# Denominator and divisibility accounting for finite contractions

The radix is a positive integer. A contraction is a finite sum of
products over tiles with integral coefficients. Signs, checks, and
sums over internal assignments enter through those coefficients.
Every tile is charged once, including tiles carrying a norm error.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

/-- An integral multiple of the indicated radix power. -/
def Grid (D n : Nat) (x : Real) : Prop :=
  Exists fun z : Int => x = (D : Real) ^ n * (z : Real)

/-- Denominators divide the indicated power. -/
def Cleared (D B : Nat) (x : Real) : Prop := Grid D 0 ((D : Real) ^ B * x)

variable {D B Q n m : Nat} {x y : Real}

theorem grid_zero (D n : Nat) : Grid D n 0 :=
  Exists.intro 0 (by simp)

theorem Grid.add (a : Grid D n x) (b : Grid D n y) : Grid D n (x + y) := by
  refine Exists.intro (a.choose + b.choose) ?_
  rw [Int.cast_add, mul_add]
  exact congr (congrArg HAdd.hAdd a.choose_spec) b.choose_spec

theorem Grid.neg (a : Grid D n x) : Grid D n (-x) := by
  refine Exists.intro (-a.choose) ?_
  rw [Int.cast_neg, mul_neg]
  exact congrArg Neg.neg a.choose_spec

theorem Grid.mul (a : Grid D n x) (b : Grid D m y) : Grid D (n + m) (x * y) := by
  refine Exists.intro (a.choose * b.choose) ?_
  rw [Int.cast_mul, pow_add]
  exact (congr (congrArg HMul.hMul a.choose_spec) b.choose_spec).trans
    (mul_mul_mul_comm _ _ _ _)

theorem Grid.weaken (a : Grid D n x) (h : m <= n) : Grid D m x := by
  refine Exists.intro ((D : Int) ^ (n - m) * a.choose) ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, <- mul_assoc, <- pow_add,
    Nat.add_sub_of_le h]
  exact a.choose_spec

/-- Multiplication by the denominator scale increases the grid exponent. -/
theorem Grid.scale (a : Grid D n x) (B : Nat) :
    Grid D (B + n) ((D : Real) ^ B * x) := by
  refine Exists.intro a.choose ?_
  have h := congrArg (fun w => (D : Real) ^ B * w) a.choose_spec
  rw [pow_add, mul_assoc]
  exact h

/-- Remove only the actually available denominator exponent. -/
theorem unscale (hD : 0 < D) (h : Grid D (B + n) ((D : Real) ^ B * x)) : Grid D n x := by
  let z := h.choose
  refine Exists.intro z ?_
  have a : (D : Real) ^ B * x = (D : Real) ^ (B + n) * (z : Real) := h.choose_spec
  rw [pow_add, mul_assoc] at a
  have p := pow_pos (Nat.cast_pos.mpr hD : (0 : Real) < D) B
  exact le_antisymm (le_of_mul_le_mul_left a.le p) (le_of_mul_le_mul_left a.ge p)

theorem Grid.cleared (a : Grid D n x) (B : Nat) : Cleared D B x :=
  (a.scale B).weaken (Nat.zero_le _)

theorem Cleared.add (a : Cleared D B x) (b : Cleared D B y) : Cleared D B (x + y) := by
  unfold Cleared at *
  rw [mul_add]
  exact a.add b

theorem Cleared.sub (a : Cleared D B x) (b : Cleared D B y) : Cleared D B (x - y) := by
  unfold Cleared at *
  rw [mul_sub, sub_eq_add_neg]
  exact a.add b.neg

/-- Both factors of the initial norm expansion have the same denominator. -/
theorem grid_split {z g l : Real} (ideal : Grid D 0 y) (approx : Cleared D B z)
    (high : Grid D Q g) (split : y = z + l + g) :
    And (Cleared D B l) (Cleared D B (y - l)) := by
  have main := approx.add (high.cleared B)
  have eq : y - (z + g) = l := by linarith
  have q := (ideal.cleared B).sub main
  rw [eq] at q
  exact And.intro q ((ideal.cleared B).sub q)

variable {S T : Type*} [Fintype S] [Fintype T]

/-- All finite signed sums preserve a common grid exponent. -/
theorem grid_sum (f : S -> Real) (h : forall i, Grid D n (f i)) :
    Grid D n (Finset.univ.sum f) := by
  refine Exists.intro (Finset.univ.sum fun i => (h i).choose) ?_
  rw [Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).choose_spec

/-- One denominator per tile, counting the extra grid powers at each tile. -/
theorem grid_product (f : T -> Real) (k : T -> Nat)
    (h : forall i, Grid D (k i) ((D : Real) ^ B * f i)) :
    Grid D (Finset.univ.sum k)
      ((D : Real) ^ (B * Fintype.card T) * Finset.univ.prod f) := by
  let z i := (h i).choose
  have p (i : T) : (D : Real) ^ B * f i = (D : Real) ^ k i * z i := (h i).choose_spec
  refine Exists.intro (Finset.univ.prod z) ?_
  have eq := Finset.prod_congr (show (Finset.univ : Finset T) = Finset.univ from rfl)
    (fun i _ => p i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, <- pow_mul, Finset.prod_pow_eq_pow_sum] at eq
  rw [Int.cast_prod]
  exact eq

/-- A coordinate of a contraction with integral local coefficients. -/
def evaluate (c : S -> Int) (f : S -> T -> Real) : Real :=
  Finset.univ.sum fun s => (c s : Real) * Finset.univ.prod (f s)

/-- The initial norm tail remains on the cleared lattice. S may index
both the discarded branches and all the internal assignments. -/
theorem grid_low (c : S -> Int) (f : S -> T -> Real)
    (h : forall s i, Cleared D B (f s i)) :
    Cleared D (B * Fintype.card T) (evaluate c f) := by
  unfold Cleared evaluate
  rw [Finset.mul_sum]
  apply grid_sum
  intro s
  rw [mul_left_comm]
  have coef : Grid D 0 (c s : Real) := Exists.intro (c s) (by simp)
  have eq := grid_product (f s) (fun _ => 0) (h s)
  simpa only [Finset.sum_const_zero, zero_add] using coef.mul eq

/-- Any occurrence of a highly divisible entry replaces its possible
denominator and earns the full combined precision. The marked subset
can depend on the configuration, including the branch. -/
theorem grid_high (hD : 0 < D) (c : S -> Int) (f : S -> T -> Real)
    (marks : S -> Finset T)
    (good : forall s i, Membership.mem (marks s) i -> Grid D Q (f s i))
    (rest : forall s i, Not (Membership.mem (marks s) i) -> Cleared D B (f s i))
    (budget : forall s, B * Fintype.card T + n <= (B + Q) * (marks s).card) :
    Grid D n (evaluate c f) := by
  classical
  apply grid_sum
  intro s
  let k i := if Membership.mem (marks s) i then B + Q else 0
  have h (i : T) : Grid D (k i) ((D : Real) ^ B * f s i) := by
    unfold k
    split
    next t => exact (good s i t).scale B
    next t => exact rest s i t
  have eq : Finset.univ.sum k = (B + Q) * (marks s).card := by
    unfold k
    rw [<- Finset.sum_filter]
    simp [mul_comm]
  have e := grid_product (f s) k h
  rw [eq] at e
  have u := unscale hD (e.weaken (budget s))
  have coef : Grid D 0 (c s : Real) := Exists.intro (c s) (by simp)
  simpa only [zero_add] using coef.mul u

/-- Convert the strict fractional cutoff to the integer exponent
test for any requested integral power at or below the ceiling. -/
theorem high_exponent {u : Real} (B Q N j : Nat) (hq : 0 < Q)
    (cut : u * N < (j : Real))
    (cap : (n : Real) - 1 < (u * Q - (1 - u) * B) * N) :
    B * N + n <= (B + Q) * j := by
  have a : 0 < (B : Real) + Q :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr hq)
  have t : ((B * N + n : Nat) : Real) < (((B + Q) * j + 1 : Nat) : Real) := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    linarith only [cap, mul_lt_mul_of_pos_left cut a]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp t)
/-- Clearing a signed branch requires no separate hypothesis on L.
The unmarked factor is still Z + G at this stage. -/
theorem grid_branch (c : S -> Int) (z l g : S -> T -> Real) (a : S -> T -> Bool)
    (ideal : forall s i, Grid D 0 (z s i + l s i + g s i))
    (approx : forall s i, Cleared D B (z s i))
    (high : forall s i, Grid D Q (g s i)) :
    Cleared D (B * Fintype.card T)
      (evaluate c (fun s i => if a s i then l s i else z s i + g s i)) := by
  apply grid_low
  intro s i
  split
  next => exact (grid_split (ideal s i) (approx s i) (high s i) rfl).1
  next => exact (approx s i).add ((high s i).cleared B)

omit [Fintype S] in
/-- Clearing the discarded part preserves the same denominator regardless
of how many branches are discarded. -/
theorem cleared_discarded {J : Type} [Fintype J] (d : J -> Nat)
    (a : J -> S -> Real) (l : Real) (N : Nat)
    (paid : forall j i, Cleared D B (a j i)) (i : S) :
    Cleared D B (discarded N l d a i) := by
  unfold Cleared discarded
  rw [Finset.mul_sum]
  apply grid_sum
  intro j
  split
  next => exact paid j i
  next => rw [mul_zero]; exact grid_zero _ _

/-- The second expansion uses the actual G entries only on the marked
set. No precision hypothesis is imposed on L. -/
theorem grid_mixed [DecidableEq T] {u : Real} (hD : 0 < D) (hQ : 0 < Q)
    (c : S -> Int) (z l g : S -> T -> Real) (a : S -> T -> Bool)
    (marks : S -> Finset T)
    (ideal : forall s i, Grid D 0 (z s i + l s i + g s i))
    (approx : forall s i, Cleared D B (z s i))
    (high : forall s i, Grid D Q (g s i))
    (cut : forall s, u * Fintype.card T < ((marks s).card : Real))
    (cap : (n : Real) - 1 < (u * Q - (1 - u) * B) * Fintype.card T) :
    Grid D n (evaluate c (fun s i =>
      if Membership.mem (marks s) i then g s i else if a s i then l s i else z s i)) := by
  refine grid_high (B := B) (Q := Q) hD c _ marks ?_ ?_ ?_
  next =>
    intro s i hm
    simp only [hm, ite_true]
    exact high s i
  next =>
    intro s i hm
    simp only [hm, ite_false]
    split
    next => exact (grid_split (ideal s i) (approx s i) (high s i) rfl).1
    next => exact approx s i
  next =>
    intro s
    exact high_exponent _ _ _ _ hQ (cut s) cap


end TensorGeometry.Sweep

end
