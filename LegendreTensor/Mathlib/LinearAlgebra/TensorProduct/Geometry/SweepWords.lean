/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepCircuit

/-!
# One ternary word for each disjoint pair of masks

The symbols 0, 1 and 2 stand for Z, L and G. We first remove conflicting
choices by their zero contribution. The remaining parametrization
preserves both counts and the signed value, even at either cutoff.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

variable {I : Type} {S T : Type u} [Fintype I]

/-- Multiplicities of the three symbols on a finite set of positions. -/
def tally (w : I -> Fin 3) (j : Fin 3) : Nat :=
  (Finset.univ.filter (fun i => w i = j)).card

theorem tally_total (w : I -> Fin 3) :
    Finset.univ.sum (tally w) = Fintype.card I := by
  have a := Finset.sum_fiberwise Finset.univ w (fun _ => (1 : Nat))
  unfold tally
  simpa using a

/-- The first and second masks read from a word. -/
def masks (w : I -> Fin 3) : Prod (I -> Bool) (Finset I) :=
  (fun i => decide (w i = 1), Finset.univ.filter (fun i => w i = 2))

theorem masks_first (w : I -> Fin 3) : errors (masks w).1 = tally w 1 := by
  simp [errors, masks, tally, Finset.sum_boole]

variable [DecidableEq I]

/-- Read G first when a pair of masks is supplied. -/
def readMasks (p : Prod (I -> Bool) (Finset I)) (i : I) : Fin 3 :=
  if Membership.mem p.2 i then 2 else if p.1 i then 1 else 0

theorem read_masks (w : I -> Fin 3) : readMasks (masks w) = w := by
  funext i
  have h : Or (w i = 0) (Or (w i = 1) (w i = 2)) := by omega
  rcases h with h | h | h <;> simp [readMasks, masks, h]

theorem masks_read (p : Prod (I -> Bool) (Finset I))
    (h : forall i, Membership.mem p.2 i -> p.1 i = false) :
    masks (readMasks p) = p := by
  apply Prod.ext
  next =>
    funext i
    by_cases hi : Membership.mem p.2 i
    next => simp [masks, readMasks, hi, h i hi]
    next => cases hb : p.1 i <;> simp [masks, readMasks, hi, hb]
  next =>
    ext i
    by_cases hi : Membership.mem p.2 i
    next => simp [masks, readMasks, hi]
    next => cases hb : p.1 i <;> simp [masks, readMasks, hi, hb]

/-- Exactly the two inclusive tests for the retained branch. -/
def allowed (N : Nat) (l u : Real) (p : Fin 3 -> Nat) : Prop :=
  And ((p 1 : Real) <= l * N) ((p 2 : Real) <= u * N)

/-- Entries of the three factors, read from the common table. -/
def Table.entry (F : Table I S T) (t : T) (s : S) (i : I) (j : Fin 3) : Real :=
  if j = 2 then F.g t s i else if j = 1 then F.l t s i else F.z t s i

variable [Fintype S]

/-- A single word with all internal assignments and their original signs. -/
def Table.value (F : Table I S T) (t : T) (w : I -> Fin 3) : Real :=
  evaluate (F.coeff t) (fun s i => F.entry t s i (w i))

theorem Table.word_value (F : Table I S T) (t : T) (w : I -> Fin 3) :
    F.value t w = F.fine (masks w).1 (masks w).2 t := by
  apply congrArg (evaluate (F.coeff t))
  funext s i
  by_cases h : w i = 2
  next => simp [Table.entry, masks, h]
  next => simp [Table.entry, masks, h]

open Classical in
/-- The first and second cutoffs select exactly these words, with no
division by the number of presentations of an assignment. -/
theorem Table.kept_words (F : Table I S T) (l u : Real) (t : T) :
    F.kept l u t = Finset.univ.sum fun w =>
      if allowed (Fintype.card I) l u (tally w) then F.value t w else 0 := by
  let f (p : Prod (I -> Bool) (Finset I)) :=
    if (errors p.1 : Real) <= l * Fintype.card I then
      if (p.2.card : Real) <= u * Fintype.card I then F.fine p.1 p.2 t else 0
    else 0
  have eq : F.kept l u t = Finset.univ.sum f := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : (errors a : Real) <= l * Fintype.card I <;> simp [ha]
  rw [eq]
  symm
  apply Fintype.sum_of_injective masks (Function.LeftInverse.injective read_masks)
  next =>
    intro p hp
    by_cases conflict : Exists fun i => And (Membership.mem p.2 i) (p.1 i = true)
    next =>
      have bad := F.fine_conflict p.1 p.2 t conflict.choose_spec.1 conflict.choose_spec.2
      simp [bad]
    next =>
      apply False.elim
      apply hp
      refine Exists.intro (readMasks p) (masks_read p ?_)
      intro i hi
      cases hb : p.1 i
      next => rfl
      next => exact False.elim (conflict (Exists.intro i (And.intro hi hb)))
  next =>
    intro w
    rw [masks_first, F.word_value]
    have card : (masks w).2.card = tally w 2 := rfl
    rw [card]
    by_cases h : (tally w 1 : Real) <= l * Fintype.card I <;> simp [allowed, h]

end TensorGeometry.Sweep

end
