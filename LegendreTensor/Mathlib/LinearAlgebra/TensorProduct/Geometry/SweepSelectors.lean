/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Diagonal
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepCenters

/-!
# One shared selector for the local sum over orders

The same diagonal label controls the local matrices at every site.
Two words with the same multiplicities differ by a permutation of the
tensor factors. Their images can therefore be summed from one fixed
reference order, even under a different local map for each word.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Sweep

universe u v w

variable {A : Type u} [Fintype A] {R : Type w} [CommSemiring R]
    {X Y : A -> Type v} [forall a, Fintype (X a)] {K : Type v} [Fintype K]

/-- One site can use its own copy of the label to choose a local map. -/
def controlled (f : K -> LocalMap R X Y) :
    LocalMap R (fun a => Prod K (X a)) Y :=
  fun a y input => f input.1 a y input.2

/-- The diagonal forces the same label in every matrix. -/
theorem act_controlled (T : Tensor R X) (f : K -> LocalMap R X Y) :
    act (controlled f) (tensor (diagonal A R K) T) =
      fun y => Finset.univ.sum fun k => act (f k) T y := by
  classical
  funext y
  let g (p : Prod (A -> K) ((a : A) -> X a)) :=
    (Finset.univ.prod fun a => f (p.1 a) a (y a) (p.2 a)) *
      (diagonal A R K p.1 * T p.2)
  have eq : act (controlled f) (tensor (diagonal A R K) T) y =
      Finset.univ.sum g := by
    apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow A (fun _ => K) X)
    intro p
    rfl
  rw [eq, Fintype.sum_prod_type, Finset.sum_comm]
  unfold diagonal act
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset K))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [ite_mul, mul_ite, kernel]

/-- A sum of arbitrary restrictions of one tensor needs just one selector. -/
theorem select_restrictions (T : Tensor R X) (V : K -> Tensor R Y)
    (h : forall k, Restricts (V k) T) :
    Restricts (fun y => Finset.univ.sum fun k => V k y) (tensor (diagonal A R K) T) := by
  refine Exists.intro (controlled (fun k => (h k).choose)) ?_
  rw [act_controlled]
  funext y
  exact Finset.sum_congr rfl fun k _ => congrFun (h k).choose_spec y

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Permute the positions separately within the three symbol fibers. -/
theorem same_order {v w : I -> Fin 3} (h : tally v = tally w) :
    Exists fun e : Equiv.Perm I => forall i, w (e i) = v i := by
  let k (j : Fin 3) : Equiv {i // v i = j} {i // w i = j} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun h j)
  refine Exists.intro (Equiv.ofFiberEquiv k) ?_
  intro i
  exact (k (v i) (Subtype.mk i rfl)).property

/-- Tensor product of a word of factors, grouped by site. -/
def ordered (V : Fin 3 -> Tensor R X) (w : I -> Fin 3) :
    Tensor R (fun a => I -> X a) :=
  fun x => Finset.univ.prod fun i => V (w i) (fun a => x a i)

/-- Reordering equal multiplicities acts separately on every site. -/
theorem ordered_restrict (V : Fin 3 -> Tensor R X) {v w : I -> Fin 3}
    (h : tally v = tally w) : Restricts (ordered V w) (ordered V v) := by
  let e := (same_order h).choose
  have he : forall i, w (e i) = v i := (same_order h).choose_spec
  let f (a : A) := Equiv.arrowCongr e (Equiv.refl (X a))
  refine Exists.intro (send R (fun a => f a)) ?_
  funext y
  have m := pushEquiv f (ordered V v) (fun a => (f a).symm (y a))
  simp only [Equiv.apply_symm_apply] at m
  apply Eq.trans m
  unfold ordered
  rw [<- Equiv.prod_comp e (fun i => V (w i) (fun a => y a i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [he]
  rfl

/-- One copy of the reference product and one shared order label
produce the whole sum. Each word may have its own subsequent restriction. -/
theorem orders_restrict {X' Y' : A -> Type} [forall a, Fintype (X' a)]
    (V : Fin 3 -> Tensor R X') (v : I -> Fin 3) (W : (I -> Fin 3) -> Tensor R Y')
    (h : forall w, tally w = tally v -> Restricts (W w) (ordered V w)) :
    Restricts (fun y => (orders I (tally v)).sum fun w => W w y)
      (tensor (diagonal A R (orders I (tally v))) (ordered V v)) := by
  let K := orders I (tally v)
  have same (w : K) : tally w.val = tally v := (Finset.mem_filter.mp w.property).2
  have eq : (fun y => K.sum fun w => W w y) =
      fun y => Finset.univ.sum fun w : K => W w.val y := by
    funext y
    exact (Finset.sum_coe_sort K (fun w => W w y)).symm
  rw [eq]
  apply select_restrictions
  intro w
  exact (h w.val (same w)).trans (ordered_restrict V (same w).symm)

end TensorGeometry.Sweep

end
