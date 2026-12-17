/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Mul

/-!
# Exterior relocation in the ordered subset basis

The two adjacent levels give an exact split of the identity wire.
The signs are products of units in the ground ring, so no division
or characteristic restriction is needed. This realizes the exterior
identity in Section 3 of Euclidean geometry in the asymptotic spectrum
of tensors in coordinates.
-/

set_option autoImplicit false

namespace TensorGeometry.Exterior

universe u v

variable {J : Type u} (R : Type v) [CommRing R] [LinearOrder J]

/-- Subsets of the coordinate alphabet of a given degree. -/
abbrev Level (J : Type u) (k : Nat) := Subtype (fun a : Finset J => a.card = k)

/-- Sign of an ordered insertion or deletion at position i. -/
def sign (i : J) (a : Finset J) : R :=
  a.prod fun j => if j < i then -1 else 1

/-- Left multiplication by the basis vector i. -/
def create (i : J) (b a : Finset J) : R :=
  if Membership.mem a i then 0 else if insert i a = b then sign R i a else 0

/-- Contraction against the dual basis vector j. -/
def contract (j : J) (b a : Finset J) : R :=
  if Membership.mem a j then (if a.erase j = b then sign R j a else 0) else 0

/-- Matrix of creation from level k to level l. -/
def creation (i : J) (k l : Nat) : Matrix (Level J l) (Level J k) R :=
  Matrix.of fun b a => create R i b.val a.val

/-- Matrix of contraction from level k to level l. -/
def contraction (j : J) (k l : Nat) : Matrix (Level J l) (Level J k) R :=
  Matrix.of fun b a => contract R j b.val a.val

private theorem sign_sq (i : J) (a : Finset J) : sign R i a * sign R i a = 1 := by
  unfold sign
  rw [<- Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split <;> simp

private theorem sign_insert (i j : J) (a : Finset J) (h : Not (Membership.mem a j)) :
    sign R i (insert j a) = (if j < i then -1 else 1) * sign R i a :=
  Finset.prod_insert h

private theorem sign_erase (i j : J) (a : Finset J) (h : Membership.mem a j) :
    sign R i a = (if j < i then -1 else 1) * sign R i (a.erase j) := by
  have e := sign_insert R i j (a.erase j) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase h] at e
  exact e

private theorem opposite {i j : J} (ne : Not (i = j)) (a : Finset J)
    (hi : Not (Membership.mem a i)) (hj : Membership.mem a j) :
    sign R j (insert i a) * sign R i a = -(sign R i (a.erase j) * sign R j a) := by
  rw [sign_insert R j i a hi, sign_erase R i j a hj]
  rcases lt_or_gt_of_ne ne with l | r
  case inl =>
    rw [ite_eq_left l, ite_eq_right (not_lt_of_ge l.le), neg_one_mul, one_mul, neg_mul,
      mul_comm (sign R j a)]
  case inr =>
    rw [ite_eq_right (not_lt_of_ge r.le), ite_eq_left r, neg_one_mul, one_mul, mul_neg,
      mul_comm (sign R j a)]

variable [Fintype J]

omit [LinearOrder J] in
/-- The wire dimension on each degree, including the empty levels. -/
theorem card_level (J : Type u) [Fintype J] (k : Nat) :
    Fintype.card (Level J k) = Nat.choose (Fintype.card J) k :=
  Fintype.card_finset_len k

/-- The route that first creates the new index and then contracts
    the old one, through the upper adjacent level. -/
def upper (k : Nat) (i j : J) : Matrix (Level J k) (Level J k) R :=
  contraction R j (k+1) k * creation R i k (k+1)

/-- The reversed route through the lower adjacent level. -/
def lower (k : Nat) (i j : J) : Matrix (Level J k) (Level J k) R :=
  creation R i (k-1) k * contraction R j k (k-1)

private theorem upper_entry {k : Nat} (i j : J) (b a : Level J k) :
    upper R k i j b a =
      if Membership.mem a.val i then 0
      else contract R j b.val (insert i a.val) * sign R i a.val := by
  rw [upper, Matrix.mul_apply]
  by_cases h : Membership.mem a.val i
  case pos =>
    rw [ite_eq_left h]
    exact Finset.sum_eq_zero (fun _ _ => by
      rw [creation, Matrix.of_apply, create, ite_eq_left h, mul_zero])
  case neg =>
    let w : Level J (k+1) := Subtype.mk (insert i a.val)
      (by rw [Finset.card_insert_of_notMem h, a.property])
    rw [ite_eq_right h, Finset.sum_eq_single w (fun y _ ne => by
      have miss : Not (insert i a.val = y.val) := fun e => ne (Subtype.ext e.symm)
      rw [creation, Matrix.of_apply, create, ite_eq_right h,
        ite_eq_right miss, mul_zero]) (by simp)]
    rw [creation, Matrix.of_apply, create, ite_eq_right h,
      ite_eq_left (show insert i a.val = w.val from rfl)]
    rfl

private theorem lower_entry {k : Nat} (i j : J) (b a : Level J k) :
    lower R k i j b a =
      if Membership.mem a.val j then create R i b.val (a.val.erase j) * sign R j a.val
      else 0 := by
  rw [lower, Matrix.mul_apply]
  by_cases h : Membership.mem a.val j
  case neg =>
    rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun _ _ => by
      rw [contraction, Matrix.of_apply, contract, ite_eq_right h, mul_zero])
  case pos =>
    let w : Level J (k-1) := Subtype.mk (a.val.erase j)
      (by rw [Finset.card_erase_of_mem h, a.property])
    rw [ite_eq_left h, Finset.sum_eq_single w (fun y _ ne => by
      have miss : Not (a.val.erase j = y.val) := fun e => ne (Subtype.ext e.symm)
      rw [contraction, Matrix.of_apply, contract, ite_eq_left h,
        ite_eq_right miss, mul_zero]) (by simp)]
    rw [contraction, Matrix.of_apply, contract, ite_eq_left h,
      ite_eq_left (show a.val.erase j = w.val from rfl)]
    rfl

private theorem diagonal_entry {k : Nat} (i : J) (b a : Level J k) :
    upper R k i i b a + lower R k i i b a = if a = b then 1 else 0 := by
  rw [upper_entry, lower_entry]
  by_cases h : Membership.mem a.val i
  case pos =>
    rw [ite_eq_left h, ite_eq_left h, zero_add, create,
      ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase h]
    have e := sign_erase R i i a.val h
    rw [ite_eq_right (lt_irrefl i), one_mul] at e
    by_cases d : a = b
    case pos =>
      rw [ite_eq_left d, ite_eq_left (congrArg Subtype.val d), <- e, sign_sq]
    case neg =>
      rw [ite_eq_right d, ite_eq_right (fun eq => d (Subtype.ext eq)), zero_mul]
  case neg =>
    rw [ite_eq_right h, ite_eq_right h, add_zero, contract,
      ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert h,
      sign_insert R i i a.val h, ite_eq_right (lt_irrefl i), one_mul]
    by_cases d : a = b
    case pos => rw [ite_eq_left d, ite_eq_left (congrArg Subtype.val d), sign_sq]
    case neg => rw [ite_eq_right d, ite_eq_right (fun eq => d (Subtype.ext eq)), zero_mul]

private theorem off_diagonal_entry {k : Nat} {i j : J} (ne : Not (i = j)) (b a : Level J k) :
    upper R k i j b a + lower R k i j b a = 0 := by
  rw [upper_entry, lower_entry]
  by_cases hi : Membership.mem a.val i
  case pos =>
    have yes := Finset.mem_erase.mpr (And.intro ne hi)
    rw [ite_eq_left hi, zero_add, create, ite_eq_left yes, zero_mul, ite_self]
  case neg =>
    rw [ite_eq_right hi]
    by_cases hj : Membership.mem a.val j
    case neg =>
      have miss : Not (Membership.mem (insert i a.val) j) :=
        fun e => (Finset.mem_insert.mp e).elim (Ne.symm ne) hj
      rw [ite_eq_right hj, contract, ite_eq_right miss, zero_mul, add_zero]
    case pos =>
      have miss : Not (Membership.mem (a.val.erase j) i) :=
        fun e => hi (Finset.mem_erase.mp e).2
      rw [ite_eq_left hj, contract, ite_eq_left (Finset.mem_insert_of_mem hj),
        Finset.erase_insert_of_ne ne, create, ite_eq_right miss]
      split
      case isTrue => rw [opposite R ne a.val hi hj, neg_add_cancel]
      case isFalse => rw [zero_mul, zero_mul, zero_add]

/-- Creation and contraction anticommute at distinct indices and
    recover the identity at equal indices. All degrees are allowed. -/
theorem split_identity (k : Nat) (i j : J) :
    upper R k i j + lower R k i j = if i = j then 1 else 0 := by
  ext b a
  rw [Matrix.add_apply]
  by_cases h : i = j
  case pos =>
    subst j
    rw [ite_eq_left rfl, Matrix.one_apply, diagonal_entry]
    simp only [eq_comm]
  case neg =>
    rw [ite_eq_right h, off_diagonal_entry R h]
    rfl

/-- First output array, for fixed entries on the unmarked indices. -/
def upperArray (k : Nat) (T : J -> R) (i : J) (b a : Level J k) : R :=
  Finset.univ.sum fun j => upper R k i j b a * T j

/-- Second output array, for the same unmarked indices. -/
def lowerArray (k : Nat) (T : J -> R) (i : J) (b a : Level J k) : R :=
  Finset.univ.sum fun j => lower R k i j b a * T j

/-- The two arrays sum to the original entry with precisely one
    equality wire on the degree-k alphabet. -/
theorem split_entry (k : Nat) (T : J -> R) (i : J) (b a : Level J k) :
    upperArray R k T i b a + lowerArray R k T i b a =
      if b = a then T i else 0 := by
  rw [upperArray, lowerArray, <- Finset.sum_add_distrib]
  have h (j : J) :
      upper R k i j b a * T j + lower R k i j b a * T j =
        (if i = j then (1 : Matrix (Level J k) (Level J k) R) else 0) b a * T j := by
    rw [<- add_mul, <- Matrix.add_apply, split_identity]
  rw [Finset.sum_eq_single i (fun j _ ne => by
    rw [h j, ite_eq_right (Ne.symm ne), Matrix.zero_apply, zero_mul]) (by simp)]
  rw [h i, ite_eq_left rfl, Matrix.one_apply, ite_mul, one_mul, zero_mul]

/-- At the upper level, only the contraction needs the old marked
    entries. Creation can take place at the new site. -/
theorem upper_factor (k : Nat) (T : J -> R) (i : J) (b a : Level J k) :
    upperArray R k T i b a =
      Finset.univ.sum fun c : Level J (k+1) =>
        creation R i k (k+1) c a *
          Finset.univ.sum (fun j => contraction R j (k+1) k b c * T j) := by
  simp only [upperArray, upper, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [mul_comm (contraction R j (k+1) k b c), mul_assoc]

/-- The lower level reverses the two matrix placements. -/
theorem lower_factor (k : Nat) (T : J -> R) (i : J) (b a : Level J k) :
    lowerArray R k T i b a =
      Finset.univ.sum fun c : Level J (k-1) =>
        creation R i (k-1) k b c *
          Finset.univ.sum (fun j => contraction R j k (k-1) c a * T j) := by
  simp only [lowerArray, lower, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end TensorGeometry.Exterior
