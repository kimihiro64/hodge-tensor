/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.RealComparison
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Diagonal
import Mathlib.Basic.NNReal.Defs
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Existence of spectral points over commutative semirings

For finite nonempty sites an ordinary spectral point exists exactly
when both the site type and the coefficient semiring are nontrivial.
Factor the output diagonal across one site and apply the rank condition
to a rectangular matrix with a right inverse. No field is needed.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {J K : Type v} {R : Type w}
    [Fintype S] [Fintype J] [Fintype K] [CommSemiring R]

/-- Two distinct sites force a full shared label to retain its size under
    restriction over any nontrivial commutative semiring. -/
theorem Restricts.diagonal_card [Nontrivial S] [Nontrivial R]
    (h : Restricts (diagonal S R J) (diagonal S R K)) :
    Fintype.card J <= Fintype.card K := by
  classical
  have e := exists_pair_ne S
  let o := e.choose
  let p := e.choose_spec.choose
  have ne : Not (p = o) := e.choose_spec.choose_spec.symm
  let g := h.choose
  let l : Matrix J K R := Matrix.of (fun i k => g o i k)
  let r : Matrix K J R := Matrix.of fun k j =>
    (Finset.univ.erase o).prod fun s => g s j k
  have eq : l * r = 1 := by
    ext i j
    let y : S -> J := fun s => if s = o then i else j
    have diag : diagonal S R J y = if i = j then 1 else 0 := by
      unfold diagonal
      rw [Finset.sum_eq_single i (fun a _ ha => by
        apply ite_eq_right
        intro he
        exact ha (by simpa [y] using congrFun he o)) (by simp)]
      have test : (fun _ : S => i) = y <-> i = j := by
        constructor
        case mp =>
          intro he
          simpa [y, ne] using congrFun he p
        case mpr =>
          intro he
          subst j
          funext s
          simp [y]
      simp only [test]
    have a : act g (diagonal S R K) y = diagonal S R J y := congrFun h.choose_spec y
    rw [actDiagonal, diag] at a
    rw [Matrix.one_apply, <- a, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    unfold kernel
    rw [<- Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
    simp only [l, r, Matrix.of_apply, y, ite_true]
    apply congrArg (fun b => g o i k * b)
    apply Finset.prod_congr rfl
    intro s hs
    rw [ite_eq_right (Finset.mem_erase.mp hs).1]
  refine card_le_of_surjective R (Matrix.toLin' l) ?_
  intro v
  refine Exists.intro (r.mulVec v) ?_
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, eq, Matrix.one_mulVec]

namespace Classes

variable [Nonempty S]

/-- The zero tensor is a restriction of every tensor. -/
theorem zero_le_class (a : Classes.{u, v, w} S R) : 0 <= a := by
  refine induction a ?_
  intro b
  change ofRep (Presentation.empty S R) <= ofRep b
  rw [ofRep_le]
  refine Exists.intro (fun _ _ _ => 0) ?_
  funext y
  simp [act, kernel, Presentation.empty]

omit [Nonempty S] in
/-- The natural scalars cannot decrease at a successor. -/
theorem no_diagonal_compression [Nontrivial S] [Nontrivial R] (n : Nat) :
    Not (((n + 1 : Nat) : Classes.{u, v, w} S R) <= (n : Classes.{u, v, w} S R)) := by
  intro bad
  have label_eq (k : Nat) :
      ofRep (label S R (ULift.{v} (Fin k))) = (k : Classes.{u, v, w} S R) := by
    rw [labelCard, Fintype.card_ulift, Fintype.card_fin]
  rw [<- label_eq (n+1), <- label_eq n, ofRep_le] at bad
  have lim := Restricts.diagonal_card (S := S) (R := R)
    (J := ULift.{v} (Fin (n+1))) (K := ULift.{v} (Fin n)) bad
  simp only [Fintype.card_ulift, Fintype.card_fin] at lim
  exact Nat.not_succ_le_self _ lim

/-- Exact existence criterion, with no field or subtraction hypothesis.
    The point preserves both semiring operations on every tensor class. -/
theorem exists_point_iff_sites_and_scalars :
    (Exists fun f : RingHom (Classes.{u, v, w} S R) NNReal => Monotone f) <->
      And (Nontrivial S) (Nontrivial R) := by
  constructor
  case mp =>
    intro e
    constructor
    case left =>
      apply Classical.byContradiction
      intro hn
      let u : Subsingleton S := not_nontrivial_iff_subsingleton.mp hn
      let : Unique S := { default := Classical.arbitrary S, uniq := fun _ => u.elim _ _ }
      have h : Not ((1 : NNReal) + 1 <= 1) := (lt_add_of_pos_right _ zero_lt_one).not_ge
      exact no_point_of_unique h e.choose e.choose_spec
    case right =>
      apply Classical.byContradiction
      intro hn
      have u := not_nontrivial_iff_subsingleton.mp hn
      have eq : (1 : Classes.{u, v, w} S R) = 0 := by
        rw [<- labelUnit]
        exact ofRep_zero _ (fun _ => u.elim _ _)
      have h := congrArg e.choose eq
      rw [map_one, map_zero] at h
      exact one_ne_zero h
  case mpr =>
    intro h
    let : Nontrivial S := h.1
    let : Nontrivial R := h.2
    let r : Set (Prod (Classes.{u, v, w} S R) (Classes.{u, v, w} S R)) :=
      fun p => p.1 <= p.2
    have e := (SemiringComparison.exists_real_iff_nat (r := r) (fun _ => le_rfl)
      (fun l m => le_trans l m) zero_le_class (fun l _ => addMono l le_rfl)
      (fun l _ => mulMono l le_rfl) exists_nat_ge).mpr no_diagonal_compression
    let f : RingHom (Classes.{u, v, w} S R) NNReal :=
      { toFun := fun a => NNReal.mk (e.choose a) (e.choose_spec.1 a)
        map_zero' := NNReal.eq (map_zero e.choose)
        map_one' := NNReal.eq (map_one e.choose)
        map_add' := fun a b => NNReal.eq (map_add e.choose a b)
        map_mul' := fun a b => NNReal.eq (map_mul e.choose a b) }
    exact Exists.intro f (fun _ _ p => NNReal.coe_le_coe.mp (e.choose_spec.2 _ _ p))

end Classes

end TensorGeometry

end
