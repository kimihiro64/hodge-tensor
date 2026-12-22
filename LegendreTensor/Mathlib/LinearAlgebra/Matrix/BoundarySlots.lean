/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.EvaluationCapacity
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.MovingGrid

/-!
# Capacity with the actual common multiplication boundary

For each type, use any finite-dimensional subspace of a commutative
domain. On a selected list each copy may realize the input by evaluation,
paying only its common boundary, or be discarded at full cost.
-/

set_option autoImplicit false

open Module

namespace Matrix.Joint
noncomputable section

variable {F I J Y B : Type} [Field F] {m r : Nat}
    (R : J -> Type) [forall j, CommRing (R j)] [forall j, IsDomain (R j)]
    [forall j, Algebra F (R j)] (P : (j : J) -> I -> R j)
    (V : (j : J) -> Submodule F (R j))

/-- The allowance for each input is shared by all copies and all letters. -/
def boundaryCover (w : Y -> I -> F) (S : Y -> Selection J)
    (d : J -> Nat) (m r : Nat) : Prop :=
  (forall j, finrank F (V j) = d j) /\
  forall y, _root_.Exists fun n : Nat => _root_.Exists fun b : Fin n -> J =>
    _root_.Exists fun h : Fin n -> Nat =>
      S y n b /\ (Finset.univ.sum fun k => d (b k)) = m /\ Finset.univ.sum h <= r /\
      forall k, h k < d (b k) ->
        d (b k) - finrank F (Submodule.productInterior (P (b k)) (V (b k))) <= h k /\
        _root_.Exists fun x : AlgHom F (R (b k)) F => forall i, x (P (b k) i) = w y i

/-- Low total loss forces one distinct coordinate per word. -/
theorem boundary_slots [Finite Y] [Fintype I] [Fintype B]
    [forall j, FiniteDimensional F (V j)] (w : Y -> I -> F) (inj : Function.Injective w)
    (alphabet : I -> B -> F) (hits : forall y i, _root_.Exists fun b => w y i = alphabet i b)
    (S : Y -> Selection J) (d : J -> Nat)
    (pos : 0 < Fintype.card (Prod I B))
    (hr : (8 * Fintype.card (Prod I B) + 1) * r < m)
    (cover : boundaryCover R P V w S d m r) :
    _root_.Exists fun f : Y -> Sigma (fun j => Fin (d j)) => Function.Injective f /\
      forall x, permits d m (S x) (f x).1 := by
  classical
  let _ := Fintype.ofFinite Y
  let L := 8 * Fintype.card (Prod I B) + 1
  have pick (y : Y) : _root_.Exists fun j => permits d m (S y) j /\
      L * (d j - finrank F (Submodule.productInterior (P j) (V j))) < d j /\
      _root_.Exists fun x : AlgHom F (R j) F => forall i, x (P j i) = w y i := by
    refine _root_.Exists.elim (cover.2 y) fun n hn => _root_.Exists.elim hn fun b hb =>
      _root_.Exists.elim hb fun h data => ?_
    have total : Finset.univ.sum (fun k => L * h k) < Finset.univ.sum (fun k => d (b k)) := by
      rw [<- Finset.mul_sum, data.2.1]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ data.2.2.1) hr
    have pickIndex : _root_.Exists fun k => L * h k < d (b k) := by
      by_contra! no
      exact total.not_ge (Finset.sum_le_sum fun k _ => no k)
    refine _root_.Exists.elim pickIndex fun k hk => ?_
    have ok := data.2.2.2 k (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by unfold L; omega)) hk)
    exact _root_.Exists.intro (b k)
      (And.intro (_root_.Exists.intro n (_root_.Exists.intro b (And.intro data.1
        (And.intro data.2.1 (_root_.Exists.intro k rfl))))) (And.intro
          (lt_of_le_of_lt (Nat.mul_le_mul_left _ ok.1) hk) ok.2))
  choose b hb using pick
  let Fiber := fun j => {y : Y // b y = j}
  have bound (j : J) : Fintype.card (Fiber j) <= d j := by
    by_cases empty : IsEmpty (Fiber j)
    next => simp
    next =>
      have elem := not_isEmpty_iff.mp empty
      let a := Classical.choice elem
      have cap := (hb a.val).2.1
      rw [a.property] at cap
      have nodes (y : Fiber j) : _root_.Exists fun x : AlgHom F (R j) F =>
          forall i, x (P j i) = w y.val i := by
        have e := (hb y.val).2.2
        rw [y.property] at e
        exact e
      choose x eq using nodes
      rw [<- cover.1 j] at cap
      rw [<- cover.1 j]
      exact Submodule.interior_capacity (fun y : Fiber j => w y.val)
        (fun _ _ e => Subtype.ext (inj e))
        alphabet (fun y => hits y.val) (P j) (V j) pos cap x eq
  let g (j : J) (x : Fiber j) := Fin.castLE (bound j) (Fintype.equivFin (Fiber j) x)
  let G : Sigma Fiber -> Sigma (fun j => Fin (d j)) := fun p => Sigma.mk p.1 (g p.1 p.2)
  have gi : Function.Injective G := by
    intro x y
    cases x with
    | mk i u =>
      cases y with
      | mk j v =>
        intro eq
        have e : i = j := congrArg Sigma.fst eq
        subst j
        have h : g i u = g i v := eq_of_heq (Sigma.mk.inj eq).2
        have same : u = v := (Fintype.equivFin (Fiber i)).injective
          (Fin.ext (congrArg (@Fin.val (d i)) h))
        rw [same]
  let emb : Y -> Sigma Fiber := fun x => Sigma.mk (b x) (Subtype.mk x rfl)
  have ei : Function.Injective emb := fun _ _ e => congrArg (fun z : Sigma Fiber => z.2.val) e
  exact _root_.Exists.intro (fun x => G (emb x))
    (And.intro (gi.comp ei) fun x => (hb x).1)

end
end Matrix.Joint
