/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
# Local signed permutations on a product of input legs

Each leg has its own permutation and a sign for each letter.
The average of the transformed column products vanishes off the
diagonal. On the diagonal it is the mean square over all input words.
The finite sums are unnormalized.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

/-- A joint input word, with possibly different alphabets. -/
abbrev Word {I : Type u} (A : I -> Type v) := (i : I) -> A i

/-- Bit values select signs independently for each letter of each leg. -/
abbrev LegSign {I : Type u} (A : I -> Type v) := (i : I) -> A i -> Bool

/-- Permute each input leg separately. -/
abbrev LegPerm {I : Type u} (A : I -> Type v) := (i : I) -> Equiv.Perm (A i)

/-- One joint choice of all the local maps. -/
abbrev Relabel {I : Type u} (A : I -> Type v) := Prod (LegPerm A) (LegSign A)

variable {I : Type u} [Fintype I] [DecidableEq I] {A : I -> Type v}
    [forall i, Fintype (A i)] [forall i, DecidableEq (A i)]

/-- The product of the local permutations. -/
def rename (p : LegPerm A) : Equiv.Perm (Word A) := Equiv.piCongrRight p

/-- Sign of one column after all its input legs have been signed. -/
def wordSign (s : LegSign A) (x : Word A) : Real :=
  Finset.univ.prod fun i => if s i (x i) then (-1 : Real) else 1

omit [DecidableEq I] [forall i, Fintype (A i)] [forall i, DecidableEq (A i)] in
/-- The column sign has unit square. -/
theorem wordSign_sq (s : LegSign A) (x : Word A) : wordSign s x ^ 2 = 1 := by
  unfold wordSign
  rw [<- Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

private def flip (k : I) (x : Word A) (s : LegSign A) : LegSign A :=
  fun i a => if And (i = k) (a = x i) then !(s i a) else s i a

omit [Fintype I] [forall i, Fintype (A i)] in
private theorem twice (k : I) (x : Word A) (s : LegSign A) :
    flip k x (flip k x s) = s := by
  funext i a
  unfold flip
  split <;> simp

omit [forall i, Fintype (A i)] in
private theorem flip_sign (k : I) (x y : Word A) (s : LegSign A) :
    wordSign (flip k x s) y = (if y k = x k then -1 else 1) * wordSign s y := by
  let f (i : I) : Real := if y i = x i then -1 else 1
  have r : (Finset.univ.prod fun i => if i = k then f i else 1) = f k := by
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _)]
  change _ = f k * _
  rw [<- r, wordSign, wordSign, <- Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = k
  next =>
    subst i
    by_cases g : y k = x k
    next => cases e : s k (x k) <;> simp [flip, f, g, e]
    next => simp [flip, f, g]
  next => simp [flip, h]

/-- One changed letter yields an involution canceling each unequal pair. -/
theorem sign_orthogonal (x y : Word A) (h : Not (x = y)) :
    (Finset.univ.sum fun s : LegSign A => wordSign s x * wordSign s y) = 0 := by
  have diff : Exists fun i => Not (y i = x i) := by
    apply Classical.byContradiction
    intro none
    exact h (funext fun i => Eq.symm (Classical.byContradiction
      (fun hn => none (Exists.intro i hn))))
  let k := diff.choose
  have d : Not (y k = x k) := diff.choose_spec
  let e : Equiv.Perm (LegSign A) :=
    { toFun := flip k x, invFun := flip k x, left_inv := twice k x, right_inv := twice k x }
  have t := Equiv.sum_comp e (fun s => wordSign s x * wordSign s y)
  have r (s : LegSign A) : wordSign (e s) x * wordSign (e s) y =
      -(wordSign s x * wordSign s y) := by
    change wordSign (flip k x s) x * wordSign (flip k x s) y = _
    simp [flip_sign, d]
  simp only [r, Finset.sum_neg_distrib] at t
  linarith

/-- The independent leg permutations act transitively on the input words.
No averaging over arbitrary permutations of the whole word is needed. -/
theorem uniform_rename (f : Word A -> Real) (x : Word A) :
    (Finset.univ.sum fun p : LegPerm A => f (rename p x)) =
      (Fintype.card (LegPerm A) : Real) *
        (Finset.univ.sum f / (Fintype.card (Word A) : Real)) := by
  have same (y : Word A) :
      (Finset.univ.sum fun p : LegPerm A => f (rename p x)) =
        Finset.univ.sum fun p : LegPerm A => f (rename p y) := by
    let v : LegPerm A := fun i => Equiv.swap (x i) (y i)
    apply Fintype.sum_equiv (Equiv.mulRight v).symm
    intro p
    apply congrArg f
    have r : rename v x = y := by
      funext i
      exact Equiv.swap_apply_left _ _
    calc
      _ = rename (((Equiv.mulRight v).symm p) * v) x := by
        exact congrArg (fun w => rename w x) ((Equiv.mulRight v).apply_symm_apply p).symm
      _ = _ := congrArg (rename ((Equiv.mulRight v).symm p)) r
  let : Nonempty (Word A) := Nonempty.intro x
  have hp : 0 < (Fintype.card (Word A) : Real) := by exact_mod_cast Fintype.card_pos
  have t := Fintype.sum_congr _ _ same
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at t
  simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
  apply le_antisymm
  all_goals
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc (Fintype.card (LegPerm A) : Real), div_mul_cancel_of_imp
      (fun h => (hp.ne' h).elim)]
    linarith

/-- The action on one row. A choice is shared by all rows and terms. -/
def signedRow (r : Relabel A) (f : Word A -> Real) (x : Word A) : Real :=
  wordSign r.2 x * f (rename r.1 x)

/-- The unnormalized Gram identity for a row of a tensor. -/
theorem signedRow_gram (f : Word A -> Real) (x y : Word A) :
    (Finset.univ.sum fun r : Relabel A => signedRow r f x * signedRow r f y) =
      if x = y then (Fintype.card (Relabel A) : Real) *
        ((Finset.univ.sum fun z => f z ^ 2) / Fintype.card (Word A)) else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases eq : x = y
  next =>
    subst y
    simp only [signedRow, <- sq, mul_pow, wordSign_sq, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, <- Finset.mul_sum, ite_true]
    rw [uniform_rename (fun z => f z ^ 2) x]
    simp only [Relabel, Fintype.card_prod, Nat.cast_mul]
    ring
  next =>
    rw [ite_eq_right eq]
    apply Finset.sum_eq_zero
    intro p _
    have r (s : LegSign A) :
        signedRow (p, s) f x * signedRow (p, s) f y =
          wordSign s x * wordSign s y * (f (rename p x) * f (rename p y)) := by
      unfold signedRow
      ring
    simp only [r, <- Finset.sum_mul, sign_orthogonal x y eq, zero_mul]

end TensorGeometry.Sweep

end
