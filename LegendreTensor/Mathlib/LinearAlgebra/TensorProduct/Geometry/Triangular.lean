/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

/-!
# Grade projections of triangular records

Projecting three words to one grade removes every strictly triangular term.
Summing the projections recovers the full weighted diagonal.
-/

set_option autoImplicit false

namespace TensorGeometry.Triangular

/-- The symbols in one leg of a tensor power. -/
abbrev Word := List Nat
/-- Integer matrix entries indexed by naturals. -/
abbrev Matrix := Nat -> Nat -> Int

/-- Every entry strictly below the diagonal vanishes. -/
def triangular (u : Matrix) := forall i j, j < i -> u i j = 0

/-- Sum of the ranks of a word's symbols. -/
def grade : Word -> Nat
  | [] => 0
  | i::x => i + grade x

/-- Each symbol is at most the specified limit. -/
def bounded (d : Nat) : Word -> Prop
  | [] => True
  | i::x => i <= d /\ bounded d x

/-- Product of the entries on a pair of words of equal length, or zero otherwise. -/
def power (u : Matrix) : Word -> Word -> Int
  | [], [] => 1
  | i::x, j::y => u i j * power u x y
  | _, _ => 0

/-- Product of the selected diagonal entries. -/
def pivot (u : Matrix) : Word -> Int
  | [] => 1
  | i::x => u i i * pivot u x

/-- The first word is encoded by a matrix and the last two are identical. -/
def tagged (u : Matrix) (x y z : Word) :=
  if y = z then power u x y else 0

/-- The three-way diagonal with pivot coefficients. -/
def diagonal (u : Matrix) (x y z : Word) :=
  if x = y /\ y = z then pivot u x else 0

/-- Simultaneous coordinate projection to one grade on all three legs. -/
def sliceAt (g : Nat) (f : Word -> Word -> Word -> Int) (x y z : Word) :=
  if grade x = g /\ grade y = g /\ grade z = g then f x y z else 0

/-- The maximal grade is bounded by word length times the symbol limit. -/
theorem gradeBound (d : Nat) (x : Word) (h : bounded d x) :
    grade x <= x.length*d := by
  induction x with
  | nil => simp [grade]
  | cons i x ih =>
    have hx := ih h.2
    have hi : i <= d := h.1
    rw [grade, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A nonzero triangular product orders the grades, with equality only on the diagonal. -/
theorem support {u : Matrix} (t : triangular u) (x y : Word)
    (h : Not (power u x y = 0)) :
    grade x <= grade y /\ (grade x = grade y -> x = y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact And.intro (Nat.le_refl _) (fun _ => rfl)
    | cons _ _ => exact False.elim (h rfl)
  | cons i x ih =>
    cases y with
    | nil => exact False.elim (h rfl)
    | cons j y =>
      rw [power] at h
      have a : i <= j := by
        by_cases hji : j < i
        . rw [t i j hji, Int.zero_mul] at h
          exact False.elim (h rfl)
        . omega
      have b : Not (power u x y = 0) := by
        intro e
        rw [e, Int.mul_zero] at h
        exact h rfl
      have r := ih y b
      rw [grade, grade]
      constructor
      . omega
      . intro e
        have e1 : i = j := by omega
        have e2 := r.2 (by omega)
        rw [e1, e2]

/-- The diagonal of the product is the product of the diagonal entries. -/
theorem pivotPower (u : Matrix) (x : Word) : power u x x = pivot u x := by
  induction x with
  | nil => rfl
  | cons i x ih => rw [power, pivot, ih]

/-- A common grade eliminates strictly triangular entries. -/
theorem gradeProjection {u : Matrix} (t : triangular u) (g : Nat)
    (x y z : Word) :
    sliceAt g (tagged u) x y z = sliceAt g (diagonal u) x y z := by
  unfold sliceAt
  split
  . rename_i h
    unfold tagged diagonal
    by_cases he : x = y
    . subst y
      simp only [pivotPower, true_and]
    . have a : power u x y = 0 := by
        apply Classical.byContradiction
        intro e
        exact he ((support t x y e).2 (h.1.trans h.2.1.symm))
      simp [he, a]
  . rfl

/-- Add the projected tensors through the specified grade. -/
def assemble (u : Matrix) (x y z : Word) : Nat -> Int
  | 0 => sliceAt 0 (tagged u) x y z
  | k+1 => assemble u x y z k + sliceAt (k+1) (tagged u) x y z

/-- The partial reconstruction is the diagonal truncated by grade. -/
theorem partialSum {u : Matrix} (t : triangular u) (x y z : Word) (k : Nat) :
    assemble u x y z k = if grade x <= k then diagonal u x y z else 0 := by
  have f (m : Nat) : sliceAt m (tagged u) x y z =
      if grade x = m then diagonal u x y z else 0 := by
    rw [gradeProjection t]
    unfold sliceAt diagonal
    grind
  induction k with
  | zero =>
    rw [assemble, f]
    grind
  | succ k ih =>
    rw [assemble, ih, f]
    grind

/-- All grades up to the length bound give the entire weighted diagonal. -/
theorem recover {u : Matrix} (t : triangular u) {d m : Nat}
    (x y z : Word) (hx : bounded d x) (hm : x.length = m) :
    assemble u x y z (m*d) = diagonal u x y z := by
  have a := gradeBound d x hx
  rw [hm] at a
  rw [partialSum t]
  simp [a]

end TensorGeometry.Triangular
