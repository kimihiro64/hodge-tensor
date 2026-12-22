/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.JointTemplates
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Joint error versus total template dimension

Choose one eigenvalue per letter and type, without requiring a
common eigenvector. If the resulting words miss a target, all copies
of any positive-dimensional type contribute at least one dimension
each to the same forbidden eigenspace for some letter. A simultaneous
determinant test bounds these counts on a single permitted sum.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F I J X : Type} [Field F] [IsAlgClosed F] {d : J -> Nat}

private theorem choose_value (T : Templates F I d) (j : J) (i : I) :
    Exists fun z : F => 0 < d j -> 0 < multiplicity T j i z := by
  by_cases pos : 0 < d j
  next =>
    have space : Nontrivial (Fin (d j) -> F) := by
      apply (Module.finrank_pos_iff (R := F)).mp
      simpa only [Module.finrank_pi, Fintype.card_fin] using pos
    refine Exists.elim ((T j i).exists_eigenvalue) fun z hz => Exists.intro z ?_
    intro _
    exact Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hz))
  next => exact Exists.intro 0 (fun h => False.elim (pos h))

omit [IsAlgClosed F] in
/-- Enlarging the alphabet to the chosen eigenvalues detects repeated
copies even when every eigenvalue lies outside the target alphabet. -/
theorem copies_le [Finite I] [Finite J] [DecidableEq J] {m r : Nat}
    (T : Templates F I d) (S : Selection J) (w : I -> F)
    (z : J -> I -> F)
    (eigen : forall j i, 0 < d j -> 0 < multiplicity T j i (z j i))
    (miss : forall j, 0 < d j -> Not (z j = w))
    (h : inClosure T r S (fun i => HSMul.hSMul (w i) (1 : Matrix (Fin m) (Fin m) F))) :
    Exists fun n : Nat => Exists fun b : Fin n -> J =>
      S n b /\ Finset.univ.sum (fun k => d (b k)) = m /\
      forall j, 0 < d j -> (Finset.univ.filter (fun k => b k = j)).card <= r := by
  let pool : Sum I (Prod J I) -> F := Sum.elim w (fun p => z p.1 p.2)
  let B := Set.range pool
  let fin : Fintype B := (Set.finite_range pool).fintype
  let u : I -> B := fun i => Subtype.mk (w i) (Exists.intro (Sum.inl i) rfl)
  have pick := simultaneous T r (fun y : B => y.val) Subtype.val_injective u h
  refine Exists.elim pick fun n hn => Exists.elim hn fun b hb => ?_
  refine Exists.intro n (Exists.intro b (And.intro hb.1 (And.intro hb.2.1 ?_)))
  intro j pos
  have someLetter : Exists fun i => Not (z j i = w i) := by
    by_contra! no
    exact miss j pos (funext no)
  refine Exists.elim someLetter fun i hi => ?_
  let y : B := Subtype.mk (z j i) (Exists.intro (Sum.inr (j,i)) rfl)
  have ne : Not (y = u i) := fun e => hi (congrArg Subtype.val e)
  rw [Finset.card_filter]
  apply le_trans _ (hb.2.2 i y ne)
  apply Finset.sum_le_sum
  intro k _
  split
  next eq =>
    rw [eq]
    exact eigen j i pos
  next => exact Nat.zero_le _

private theorem sum_copies [Fintype J] [DecidableEq J] {n r : Nat} (b : Fin n -> J)
    (h : forall j, 0 < d j -> (Finset.univ.filter (fun k => b k = j)).card <= r) :
    Finset.univ.sum (fun k => d (b k)) <= Finset.univ.sum d * r := by
  have one (j : J) : Finset.univ.sum (fun k => if b k = j then d j else 0) <= d j * r := by
    rw [<- Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rcases Nat.eq_zero_or_pos (d j) with e | p
    next => simp [e]
    next => exact Nat.mul_le_mul_left _ (h j p)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => one j)
  rw [Finset.sum_comm, <- Finset.sum_mul] at total
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using total

/-- For distinct scalar tuples, the list has at least one type per
target or its total dimension times the joint error allowance covers
the entire memory. This permits arbitrary nondiagonalizable templates. -/
theorem dimension_cost [Finite I] [Fintype J] [Fintype X] [DecidableEq J]
    {m r : Nat} (T : Templates F I d) (S : X -> Selection J)
    (w : X -> I -> F) (inj : Function.Injective w)
    (h : forall x, inClosure T r (S x)
      (fun i => HSMul.hSMul (w x i) (1 : Matrix (Fin m) (Fin m) F))) :
    Fintype.card X <= Fintype.card J \/
      (m <= Finset.univ.sum d * r /\
      Exists fun x => Exists fun n : Nat => Exists fun b : Fin n -> J =>
        S x n b /\ Finset.univ.sum (fun k => d (b k)) = m /\
        forall j, 0 < d j -> (Finset.univ.filter (fun k => b k = j)).card <= r) := by
  let z := fun j i => Classical.choose (choose_value T j i)
  have eigen (j : J) (i : I) : 0 < d j -> 0 < multiplicity T j i (z j i) :=
    Classical.choose_spec (choose_value T j i)
  by_cases all : forall x, Exists fun j => 0 < d j /\ z j = w x
  next =>
    left
    let f := fun x => Classical.choose (all x)
    have matchWord (x : X) : z (f x) = w x := (Classical.choose_spec (all x)).2
    exact Fintype.card_le_of_injective f (fun x y e => inj
      ((matchWord x).symm.trans ((congrArg z e).trans (matchWord y))))
  next =>
    right
    have lost : Exists fun x => forall j, 0 < d j -> Not (z j = w x) := by
      by_contra! no
      exact all no
    refine Exists.elim lost fun x miss => ?_
    refine Exists.elim (copies_le T (S x) (w x) z eigen miss (h x)) fun n hn => ?_
    refine Exists.elim hn fun b hb => ?_
    exact And.intro (hb.2.1.symm.trans_le (sum_copies b hb.2.2))
      (Exists.intro x (Exists.intro n (Exists.intro b hb)))

end
end Matrix.Joint
