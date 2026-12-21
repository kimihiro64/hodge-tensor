/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularOrder

/-!
# Tensor products in the modular preorder

The product part of Lemma 5.2 in Arithmetic tensor geometry. Relabeling
inputs and outputs is free at finite precision. For a factor of height k,
tensoring an identity with each map keeps both the number of copies and
the map height. The same k extra bits pay for both errors.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Modular

open Sweep

universe u v

variable {A : Type u} {X Y Z X' Y' : A -> Type v}
    {T : Tensor Real X} {U : Tensor Real Y} {V : Tensor Real Z}

section FiniteTest

variable [Fintype A] [forall i, Fintype (Y i)] [forall i, Fintype (Y' i)]
    [forall i, Fintype (Z i)] {h k d : Nat} {L : Real}

/-- Reindex the two ends independently, without changing a finite test's costs. -/
theorem Test.reindex (p : Test L h d T U)
    (a : forall i, Equiv (X' i) (X i)) (b : forall i, Equiv (Y' i) (Y i)) :
    Test L h d (fun x => T (fun i => a i (x i))) (fun y => U (fun i => b i (y i))) := by
  classical
  refine Exists.elim p (fun J hJ => ?_)
  refine Exists.elim hJ (fun inst state => ?_)
  refine Exists.intro J (Exists.intro inst (And.intro state.1 ?_))
  refine Exists.elim state.2 (fun f hf => ?_)
  let g : J -> LocalMap Real Y' X' := fun j i x y => f j i (a i x) (b i y)
  refine Exists.intro g (And.intro (fun j i x y => hf.1 j i (a i x) (b i y)) ?_)
  intro x
  have eq : batch g (fun y => U (fun i => b i (y i))) x =
      batch f U (fun i => a i (x i)) := by
    unfold batch
    apply Finset.sum_congr rfl
    intro j _
    unfold act
    exact Fintype.sum_equiv (Equiv.piCongrRight b) _ _ (fun _ => rfl)
  rw [eq]
  exact hf.2 _

/-- The identity on the new factor only inserts zeros and ones, and the
entry bound of the factor controls both errors of the product. -/
theorem Test.tensor_left (p : Test L h (k + d) T U) (hv : forall z, Height k (V z)) :
    Test L h d (tensor V T) (tensor V U) := by
  refine Exists.elim p (fun J hJ => ?_)
  refine Exists.elim hJ (fun inst state => ?_)
  refine Exists.intro J (Exists.intro inst (And.intro state.1 ?_))
  refine Exists.elim state.2 (fun f hf => ?_)
  refine Exists.intro (fun j => tensorMap (identity Real Z) (f j)) (And.intro ?_ ?_)
  next =>
    intro j i x y
    simp only [tensorMap, identity]
    split
    next => rw [one_mul]; exact hf.1 j i _ _
    next => rw [zero_mul]; exact height_zero _
  next =>
    intro x
    simp only [batch, actTensor, actIdentity, tensor, <- Finset.mul_sum]
    exact (hf.2 _).scale (hv _)

end FiniteTest

/-- One uniform bound for the denominators and magnitudes of a finite tensor. -/
theorem Dyadic.height [Finite A] [forall i, Finite (X i)] (ht : Dyadic T) :
    Exists fun k => forall x, Height k (T x) := by
  classical
  let _ := Fintype.ofFinite ((i : A) -> X i)
  refine Exists.elim (finite_bound T) (fun b hb => ?_)
  let d := fun x => (ht x).choose
  let m := Finset.univ.sum d
  refine Exists.intro (m + b) ?_
  intro x
  have l : d x <= m := Finset.single_le_sum (f := d)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have le : d x <= m + b := l.trans (Nat.le_add_right _ _)
  refine And.intro ?_ ((hb x).trans (two_mono (Nat.le_add_left _ _)))
  have cl : Cleared 2 (d x) (T x) := (ht x).choose_spec
  have inc := (cl.scale (m + b - d x)).weaken (Nat.zero_le _)
  unfold Cleared
  rw [<- mul_assoc, <- pow_add, Nat.sub_add_cancel le] at inc
  exact inc

/-- The denominator and magnitude exponents add under tensor product. -/
theorem Dyadic.tensor_prod (ht : Dyadic T) (hu : Dyadic U) : Dyadic (tensor T U) := by
  intro x
  refine Exists.elim (ht (fun i => (x i).1)) (fun a ha => ?_)
  refine Exists.elim (hu (fun i => (x i).2)) (fun b hb => ?_)
  refine Exists.intro (a + b) ?_
  unfold Cleared tensor
  rw [pow_add, mul_mul_mul_comm]
  exact ha.mul hb

/-- Separate paired letters into two words at one site. -/
def splitWords (X Y : A -> Type v) (n : Nat) (i : A) :
    Equiv (Words (fun j => Prod (X j) (Y j)) n i) (Prod (Words X n i) (Words Y n i)) where
  toFun w := (fun j => (w j).1, fun j => (w j).2)
  invFun p j := (p.1 j, p.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem power_tensor (T : Tensor Real X) (U : Tensor Real Y) (n : Nat) :
    power (tensor T U) n =
      fun x => tensor (power T n) (power U n) (fun i => splitWords X Y n i (x i)) := by
  funext x
  simp only [power, tensor, Finset.prod_mul_distrib]
  rfl

variable [Fintype A] [forall i, Fintype (Y i)] [forall i, Fintype (Z i)]

/-- A fixed factor of height k consumes k bits per letter. The resulting
test keeps the original copy budget and height, even for an empty alphabet. -/
theorem Test.power_tensor_left {n k h d : Nat} {L : Real}
    (p : Test L h ((k + d) * n) (power T n) (power U n))
    (hv : forall z, Height k (V z)) :
    Test L h (d * n) (power (tensor V T) n) (power (tensor V U) n) := by
  have hvn (z) : Height (k * n) (power V n z) := by
    simpa only [Finset.card_univ, Fintype.card_fin, power] using
      height_product Finset.univ (fun j : Fin n => V (fun i => z i j)) (fun _ => hv _)
  rw [Nat.add_mul] at p
  rw [power_tensor, power_tensor]
  exact (p.tensor_left hvn).reindex (splitWords Z X n) (splitWords Z Y n)

/-- Compatibility with grouped products, before passing to classes. -/
theorem Order.tensor_left (p : Order T U) (hv : Dyadic V) :
    Order (tensor V T) (tensor V U) := by
  refine And.intro p.1 (And.intro (hv.tensor_prod p.2.1) (And.intro (hv.tensor_prod p.2.2.1) ?_))
  intro eps he c hc
  refine Exists.elim hv.height (fun k hV => ?_)
  refine Exists.elim (p.2.2.2 eps he (k + c) (hc.trans_le (Nat.le_add_left _ _)))
    (fun h ph => ?_)
  refine Exists.elim ph (fun N ok => ?_)
  exact Exists.intro h (Exists.intro N (fun n hn => (ok n hn).power_tensor_left hV))

omit [Fintype A] in
theorem embed_prod (P Q : Presentation.{u, v, 0} A Rat) :
    embed (P.prod Q) = tensor (embed P) (embed Q) := by
  funext x
  simp only [embed, Presentation.prod, tensor, Rat.cast_mul]

variable {a b c d : Classes.{u, v, 0} A Rat}

/-- Any common rational tensor factor preserves the modular comparison. -/
theorem ClassOrder.mul_left (p : ClassOrder a b) (c : Classes.{u, v, 0} A Rat) :
    ClassOrder (c * a) (c * b) := by
  refine Exists.elim p (fun P hp => ?_)
  refine Exists.elim hp (fun Q hq => ?_)
  have sites := hq.2.2.1
  let o := Classical.choice (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) sites))
  refine Exists.elim (dyadic_rep o c) (fun R hr => ?_)
  rw [<- hr.1, <- hq.1, <- hq.2.1, Classes.ofRep_mul, Classes.ofRep_mul]
  refine Exists.intro (R.prod P) (Exists.intro (R.prod Q) (And.intro rfl (And.intro rfl ?_)))
  rw [embed_prod, embed_prod]
  exact hq.2.2.tensor_left hr.2

/-- The product law of Lemma 5.2 on rational restriction classes. -/
theorem ClassOrder.mul (p : ClassOrder a b) (q : ClassOrder c d) :
    ClassOrder (a * c) (b * d) := by
  have h := p.mul_left c
  rw [mul_comm c a, mul_comm c b] at h
  exact h.trans (q.mul_left b)

end TensorGeometry.Modular

end
