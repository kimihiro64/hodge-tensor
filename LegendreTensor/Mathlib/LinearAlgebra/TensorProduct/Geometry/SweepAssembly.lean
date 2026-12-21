/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepPartition

/-!
# Assembling the common table along signed sweeps

The new internal assignment is the unpermuted input word and the
old assignment. Its sign enters the integer coefficient exactly once.
Only a split tile creates another position in the table.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

variable {I J : Type} {S T U : Type u} {D B Q : Nat}

/-- The trivial indexing of the empty correction mask. -/
def firstMask : Equiv Unit (Empty -> Bool) where
  toFun _ := Empty.elim
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => Empty.elim i

/-- Give the new tile the position none. -/
def extendMask (p : Equiv J (I -> Bool)) : Equiv (Prod J Bool) (Option I -> Bool) where
  toFun j i := Option.elim i j.2 (p j.1)
  invFun f := (p.symm (fun i => f (some i)), f none)
  left_inv j := by simp
  right_inv f := by
    funext i
    cases i <;> simp

theorem extendMask_count [Fintype I] (p : Equiv J (I -> Bool)) :
    (fun j => errors (extendMask p j)) = bump (fun j => errors (p j)) := by
  funext j
  change (Finset.univ.sum fun i => if extendMask p j i then 1 else 0) = _
  rw [Fintype.sum_option]
  change (if j.2 then 1 else 0) + errors (p j.1) =
    if j.2 then errors (p j.1) + 1 else errors (p j.1)
  split <;> simp [add_comm]

/-- The starting coefficient carries the entire integral input array. -/
def Table.start (v : T -> Int) : Table Empty PUnit T where
  coeff t _ := v t
  z _ _ := Empty.elim
  l _ _ := Empty.elim
  g _ _ := Empty.elim

theorem Table.start_coarse (v : T -> Int) (a : Empty -> Bool) :
    (Table.start v).coarse a = fun t => (v t : Real) := by
  funext t
  simp [Table.start, Table.coarse, evaluate]

/-- Reindex the open coordinates, preserving all internal assignments. -/
def Table.change (F : Table I S T) (p : Equiv U T) : Table I S U where
  coeff t := F.coeff (p t)
  z t := F.z (p t)
  l t := F.l (p t)
  g t := F.g (p t)

variable {X O W : Type u} {A : X -> Type u} [Fintype X]

/-- Integer version of the column sign. -/
def intSign (s : LegSign A) (x : Word A) : Int :=
  Finset.univ.prod fun i => if s i (x i) then (-1 : Int) else 1

theorem intSign_cast (s : LegSign A) (x : Word A) :
    (intSign s x : Real) = wordSign s x := by
  simp [intSign, wordSign, Int.cast_prod, apply_ite Int.cast]

/-- An integral check contributes a single signed integer factor. -/
def Table.check (F : Table I S (Prod W (Word A))) (r : Relabel A)
    (V : Prod O (Word A) -> Int) : Table I (Prod (Word A) S) (Prod O W) where
  coeff t a := intSign r.2 a.1 * V (t.1, rename r.1 a.1) * F.coeff (t.2, a.1) a.2
  z t a := F.z (t.2, a.1) a.2
  l t a := F.l (t.2, a.1) a.2
  g t a := F.g (t.2, a.1) a.2

/-- Append a tile. All three factors use the same relabeled input. -/
def Table.tile (F : Table I S (Prod W (Word A))) (r : Relabel A)
    (Z L G : Prod O (Word A) -> Real) :
    Table (Option I) (Prod (Word A) S) (Prod O W) where
  coeff t a := intSign r.2 a.1 * F.coeff (t.2, a.1) a.2
  z t a i := Option.elim i (Z (t.1, rename r.1 a.1)) (F.z (t.2, a.1) a.2)
  l t a i := Option.elim i (L (t.1, rename r.1 a.1)) (F.l (t.2, a.1) a.2)
  g t a i := Option.elim i (G (t.1, rename r.1 a.1)) (F.g (t.2, a.1) a.2)

theorem Table.tile_valid {F : Table I S (Prod W (Word A))} (h : F.valid D B Q)
    (r : Relabel A) {Z L G : Prod O (Word A) -> Real}
    (localGrid : forall i, Legal D B Q (Z i) (L i) (G i)) :
    (F.tile r Z L G).valid D B Q := by
  intro t a i
  cases i with
  | none => exact localGrid (t.1, rename r.1 a.1)
  | some j => exact h (t.2, a.1) a.2 j

variable [Fintype I] [Fintype S] [DecidableEq X] [forall i, Fintype (A i)]

/-- Exact row identity for the check operation. -/
theorem Table.check_coarse (F : Table I S (Prod W (Word A))) (r : Relabel A)
    (V : Prod O (Word A) -> Int) (a : I -> Bool) :
    (F.check r V).coarse a = sweep r (fun i => (V i : Real)) (F.coarse a) := by
  funext t
  simp only [Table.coarse, Table.check, evaluate, Fintype.sum_prod_type, Int.cast_mul,
    intSign_cast, sweep, contractRow, signedRow, Finset.mul_sum, mul_assoc]

/-- One column factor multiplies the entire previous signed sum. -/
theorem Table.tile_row (F : Table I S (Prod W (Word A))) (r : Relabel A)
    (Z L G : Prod O (Word A) -> Real) (a : Option I -> Bool) :
    (F.tile r Z L G).coarse a =
      sweep r (fun i => if a none then L i else Z i + G i)
        (F.coarse (fun i => a (some i))) := by
  funext t
  simp only [Table.coarse, Table.tile, evaluate, Fintype.sum_prod_type, Int.cast_mul,
    intSign_cast, Fintype.prod_option, Option.elim, sweep, contractRow, signedRow,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro s _
  exact mul_mul_mul_comm _ _ _ _

/-- The same table gives both branches, including the subtraction Y-L
in the actual sweep. -/
theorem Table.tile_coarse (F : Table I S (Prod W (Word A))) (r : Relabel A)
    (Z L G : Prod O (Word A) -> Real) (p : Equiv J (I -> Bool)) :
    (fun j => (F.tile r Z L G).coarse (extendMask p j)) =
      branch r (Z + L + G) L (fun j => F.coarse (p j)) := by
  funext j
  rw [F.tile_row]
  have eq : Z + L + G - L = Z + G := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  by_cases h : j.2 = true <;> simp [extendMask, branch, h, eq]
  rfl

end TensorGeometry.Sweep

end
