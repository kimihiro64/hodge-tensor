/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepTerms

/-!
# Joint norm and divisibility truncation of a single table

The two cutoffs are strict on the discarded side. A mask of small
errors is tested before summing over subsets of divisible entries.
The table selected by the norm bound gives the divisibility estimate
without a second choice.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

variable {I : Type} {S T : Type u} {J : Type}
    [Fintype I] [Fintype S] [DecidableEq I]

/-- Number of small-error positions. -/
def errors (a : I -> Bool) : Nat :=
  Finset.univ.sum fun i => if a i then 1 else 0

/-- The small tail, discarded before separating off the divisible terms. -/
def Table.small (F : Table I S T) (l : Real) : T -> Real :=
  discarded (Fintype.card I) l errors F.coarse

/-- Retain both kinds of error up to and including their cutoffs. -/
def Table.kept (F : Table I S T) (l u : Real) (t : T) : Real :=
  Finset.univ.sum fun a : I -> Bool =>
    if (errors a : Real) <= l * Fintype.card I then
      Finset.univ.sum fun m : Finset I =>
        if (m.card : Real) <= u * Fintype.card I then F.fine a m t else 0
    else 0

/-- Terms discarded only at the second cutoff. -/
def Table.excess (F : Table I S T) (l u : Real) (t : T) : Real :=
  Finset.univ.sum fun a : I -> Bool =>
    if (errors a : Real) <= l * Fintype.card I then
      Finset.univ.sum fun m : Finset I =>
        if u * Fintype.card I < (m.card : Real) then F.fine a m t else 0
    else 0

/-- The two parts of the second expansion recover the retained first sum. -/
theorem Table.regroup (F : Table I S T) (l u : Real) :
    F.kept l u + F.excess l u = retained (Fintype.card I) l errors F.coarse := by
  funext t
  simp only [Table.kept, Table.excess, Pi.add_apply, retained, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split
  next =>
    rw [<- F.fine_sum a t, <- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rcases le_or_gt (m.card : Real) (u * Fintype.card I) with h | h
    next => simp [h, h.not_gt]
    next => simp [h, h.not_ge]
  next => exact zero_add _

variable {D B Q n : Nat} {F : Table I S T}

/-- No second choice or further denominator is needed. -/
theorem Table.excess_grid (h : F.valid D B Q) (hd : 0 < D) (hq : 0 < Q)
    (l u : Real) (t : T)
    (cap : (n : Real) - 1 < (u * Q - (1 - u) * B) * Fintype.card I) :
    Grid D n (F.excess l u t) := by
  apply grid_sum
  intro a
  split
  next =>
    apply grid_sum
    intro m
    split
    next cut => exact Table.fine_grid h a m t hd hq cut cap
    next => exact grid_zero _ _
  next => exact grid_zero _ _

/-- A predicate on an actual table and its ideal contraction. -/
abbrev Traces (I : Type) (S T : Type u) := Table I S T -> (T -> Real) -> Prop

/-- A schedule records the table as well as the chosen ideal output.
The bijection prevents duplication or deletion of small-error masks. -/
def realized (D B Q : Nat) (p : Equiv J (I -> Bool)) (P : Traces I S T) :
    Outputs J T := fun a y =>
  Exists fun F : Table I S T =>
    And (P F y) (And (F.valid D B Q) (a = fun j => F.coarse (p j)))

/-- The three pieces are explicit sums on the same assignment space. -/
def Truncated (D B n : Nat) (l u bound : Real) (F : Table I S T)
    (y : T -> Real) : Prop :=
  And (F.kept l u + F.excess l u + F.small l = y)
    (forall t, And (|F.small l t| <= bound)
      (And (Cleared D (B * Fintype.card I) (F.small l t))
        (Grid D n (F.excess l u t))))

variable [Fintype J] {p : Equiv J (I -> Bool)}

theorem Table.mask_small (F : Table I S T) (p : Equiv J (I -> Bool)) (l : Real) :
    discarded (Fintype.card I) l (fun j => errors (p j))
      (fun j => F.coarse (p j)) = F.small l := by
  funext t
  exact Equiv.sum_comp p
    (fun a => if l * Fintype.card I < (errors a : Real) then F.coarse a t else 0)

theorem Table.mask_retained (F : Table I S T) (p : Equiv J (I -> Bool)) (l : Real) :
    retained (Fintype.card I) l (fun j => errors (p j))
      (fun j => F.coarse (p j)) = retained (Fintype.card I) l errors F.coarse := by
  funext t
  exact Equiv.sum_comp p
    (fun a => if (errors a : Real) <= l * Fintype.card I then F.coarse a t else 0)

/-- Simultaneous entrywise truncation with all branch choices preserved. -/
theorem joint_truncation [Fintype T] {b e q : Real} {P : Traces I S T}
    (h : Schedule b e (Fintype.card I) (fun j => errors (p j)) (realized D B Q p P))
    (hd : 0 < D) (hq : 0 < Q) (he : 0 <= e) (hw : 1 <= q) (l u : Real)
    (cap : (n : Real) - 1 < (u * Q - (1 - u) * B) * Fintype.card I) :
    Exists fun F => Exists fun y => And (P F y)
      (And (F.valid D B Q)
        (Truncated D B n l u (tailBase e q l ^ Fintype.card I * b) F y)) := by
  refine Exists.elim (sweep_tail h he hw l) (fun a out => ?_)
  refine Exists.elim out (fun y sel => ?_)
  refine Exists.elim sel.1 (fun F ht => ?_)
  have part := sel.2.1
  have small := sel.2.2
  have trace := ht.1
  have legal := ht.2.1
  rw [ht.2.2] at part small
  rw [F.mask_retained p, F.mask_small p] at part
  rw [F.mask_small p] at small
  refine Exists.intro F (Exists.intro y
    (And.intro trace (And.intro legal (And.intro ?_ ?_))))
  next =>
    rw [F.regroup]
    exact part
  next =>
    intro t
    exact And.intro (small t)
      (And.intro (cleared_discarded errors F.coarse l (Fintype.card I)
        (Table.coarse_cleared legal) t) (Table.excess_grid legal hd hq l u t cap))

end TensorGeometry.Sweep

end
