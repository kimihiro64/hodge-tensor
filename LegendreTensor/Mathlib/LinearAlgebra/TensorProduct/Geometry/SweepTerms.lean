/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepGrid

/-!
# Two nested expansions of one signed configuration sum

The coefficients and local entries do not depend on the branch choices.
Each position is either a small error, a divisible correction or a main
entry. The second expansion excludes all double selections.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

/-- A common table of entries. S indexes assignments of internal letters,
I indexes split tiles and T indexes boundary entries. -/
structure Table (I : Type) (S T : Type u) where
  /-- Signed coefficient of each internal assignment at a fixed boundary. -/
  coeff : T -> S -> Int
  /-- Main entry of each split tile for the given output and assignment. -/
  z : T -> S -> I -> Real
  /-- Small real error at the same local address. -/
  l : T -> S -> I -> Real
  /-- Divisible correction at the same local address. -/
  g : T -> S -> I -> Real

variable {I : Type} {S T : Type u} {D B Q n : Nat}

/-- Denominator and precision at one tile. -/
def Legal (D B Q : Nat) (z l g : Real) : Prop :=
  And (Grid D 0 (z + l + g)) (And (Cleared D B z) (Grid D Q g))

/-- Uniform arithmetic hypotheses on the entries, before either expansion. -/
def Table.valid (F : Table I S T) (D B Q : Nat) : Prop :=
  forall t s i, Legal D B Q (F.z t s i) (F.l t s i) (F.g t s i)

variable [Fintype I] [Fintype S]

/-- A first-stage branch, with the complement of L kept intact. -/
def Table.coarse (F : Table I S T) (a : I -> Bool) (t : T) : Real :=
  evaluate (F.coeff t) (fun s i => if a i then F.l t s i else F.z t s i + F.g t s i)

/-- The denominator is uniform across first-stage branches. -/
theorem Table.coarse_cleared {F : Table I S T} (h : F.valid D B Q)
    (a : I -> Bool) (t : T) :
    Cleared D (B * Fintype.card I) (F.coarse a t) :=
  grid_branch (F.coeff t) (F.z t) (F.l t) (F.g t) (fun _ => a)
    (fun s i => (h t s i).1) (fun s i => (h t s i).2.1)
    (Q := Q) (fun s i => (h t s i).2.2)

variable [DecidableEq I]

/-- A second-stage branch. The mask a specifies the L entries, m the G
entries. A conflict has zero coefficient and is never counted twice. -/
def Table.fine (F : Table I S T) (a : I -> Bool) (m : Finset I) (t : T) : Real :=
  evaluate (F.coeff t) (fun s i =>
    if Membership.mem m i then (if a i then 0 else F.g t s i)
    else if a i then F.l t s i else F.z t s i)

theorem Table.fine_conflict (F : Table I S T) (a : I -> Bool) (m : Finset I)
    (t : T) {i : I} (hi : Membership.mem m i) (ha : a i = true) :
    F.fine a m t = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, ha])

/-- Distribute the sum of the two possible local factors over all marks. -/
theorem expand_marks (f g : I -> Real) :
    (Finset.univ.sum fun m : Finset I => Finset.univ.prod fun i =>
      if Membership.mem m i then f i else g i) =
    Finset.univ.prod (fun i => f i + g i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.prod_ite]
  have yes : Finset.univ.filter (fun i => Membership.mem m i) = m := by
    ext i
    simp
  have no : Finset.univ.filter (fun i => Not (Membership.mem m i)) =
      Finset.univ \ m := by
    ext i
    simp
  rw [yes, no]

/-- The sum over marks recovers the entire first-stage branch, with
its original integer coefficients and signs. -/
theorem Table.fine_sum (F : Table I S T) (a : I -> Bool) (t : T) :
    (Finset.univ.sum fun m => F.fine a m t) = F.coarse a t := by
  unfold Table.fine Table.coarse evaluate
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [<- Finset.mul_sum, expand_marks]
  apply congrArg (fun x => (F.coeff t s : Real) * x)
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all [add_comm]

/-- Every marked term above the precision cutoff lies in the same grid. -/
theorem Table.fine_grid {F : Table I S T} (h : F.valid D B Q)
    (a : I -> Bool) (m : Finset I) (t : T) {u : Real}
    (hd : 0 < D) (hq : 0 < Q)
    (cut : u * Fintype.card I < (m.card : Real))
    (cap : (n : Real) - 1 < (u * Q - (1 - u) * B) * Fintype.card I) :
    Grid D n (F.fine a m t) := by
  refine grid_high (B := B) (Q := Q) hd (F.coeff t) _ (fun _ => m) ?_ ?_
    (fun _ => high_exponent _ _ _ _ hq cut cap)
  next =>
    intro s i hi
    rw [ite_eq_left hi]
    split
    next => exact grid_zero _ _
    next => exact (h t s i).2.2
  next =>
    intro s i hi
    rw [ite_eq_right hi]
    split
    next =>
      have q := h t s i
      exact (grid_split q.1 q.2.1 q.2.2 rfl).1
    next => exact (h t s i).2.1

end TensorGeometry.Sweep

end
