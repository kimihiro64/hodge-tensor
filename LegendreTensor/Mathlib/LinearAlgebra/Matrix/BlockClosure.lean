/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Simultaneous closure with a relative rank allowance

A separate approximation at each control value gives a single
block diagonal computation with the same relative rank allowance.
Polynomial substitution keeps all occurrences of a block together.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F X W : Type} [Field F] [Fintype X] [DecidableEq X] [Fintype W]

/-- Polynomial closure of permitted matrices plus one rank correction.
The allowance is cross multiplied by u, so no rounding is implicit. -/
def corrected (u b : Nat) (P : Matrix W W F -> Prop) (A : Matrix W W F) : Prop :=
  forall p : MvPolynomial (Prod W W) F,
    (forall B, P B -> forall E : Matrix W W F, u * E.rank <= b * Fintype.card W ->
      MvPolynomial.eval (fun i => (B+E) i.1 i.2) p = 0) ->
    MvPolynomial.eval (fun i => A i.1 i.2) p = 0

/-- A coordinate substitution into a polynomial test. -/
theorem evaluate_test {I J : Type} (a : I -> F)
    (b : J -> MvPolynomial I F) (p : MvPolynomial J F) :
    MvPolynomial.eval a (MvPolynomial.aeval b p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (b i)) p := by
  have e : (MvPolynomial.eval a).comp (MvPolynomial.aeval b).toRingHom =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (b i)) := by
    ext i <;> simp
  exact DFunLike.congr_fun e p

/-- Restrict the range of the whole operator to each of its output blocks. -/
theorem block_rank (M : X -> Matrix W W F) :
    (blockDiagonal M).rank <= Finset.univ.sum fun x => (M x).rank := by
  let S := LinearMap.range (blockDiagonal M).mulVecLin
  let U := fun x => LinearMap.range (M x).mulVecLin
  have mem (v : S) (x : X) : Membership.mem (U x) (fun i => v.val (i,x)) := by
    refine Exists.elim v.property fun w hw => ?_
    refine Exists.intro (fun j => w (j,x)) ?_
    funext i
    rw [<- hw]
    simp only [mulVecLin_apply, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let f : LinearMap (RingHom.id F) S ((x : X) -> U x) :=
    { toFun := fun v x => Subtype.mk _ (mem v x)
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  have inj : Function.Injective f := by
    intro v w e
    apply Subtype.ext
    funext p
    exact congrFun (congrArg Subtype.val (congrFun e p.2)) p.1
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h
  exact h

/-- Permitted direct sums keep the choice for each control value. -/
def controlled (P : X -> Matrix W W F -> Prop) (A : Matrix (Prod W X) (Prod W X) F) : Prop :=
  Exists fun M : X -> Matrix W W F => (forall x, P x (M x)) /\ A = blockDiagonal M

private theorem add_errors {u b : Nat} (E : X -> Matrix W W F)
    (h : forall x, u * (E x).rank <= b * Fintype.card W) :
    u * (blockDiagonal E).rank <= b * Fintype.card (Prod W X) := by
  refine (Nat.mul_le_mul_left _ (block_rank E)).trans ?_
  rw [Finset.mul_sum, Fintype.card_prod]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm, Nat.mul_assoc]

set_option maxHeartbeats 750000 in
-- Induct over whole message blocks inside a polynomial in all matrix entries.
theorem controlled_corrected {u b : Nat} {P : X -> Matrix W W F -> Prop}
    {A : X -> Matrix W W F} (h : forall x, corrected u b (P x) (A x)) :
    corrected u b (controlled P) (blockDiagonal A) := by
  intro p vanish
  let test := fun B : X -> Matrix W W F =>
    MvPolynomial.eval (fun i => blockDiagonal B i.1 i.2) p
  suffices aux : forall s : Finset X, forall B : X -> Matrix W W F,
      (forall x, Membership.mem s x -> B x = A x) ->
      (forall x, Not (Membership.mem s x) -> Exists fun M => P x M /\
        Exists fun E : Matrix W W F => u * E.rank <= b * Fintype.card W /\ B x = M + E) ->
      test B = 0 by
    exact aux Finset.univ A (fun _ _ => rfl) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B _ hb
    choose M hm using fun x => hb x (Finset.notMem_empty x)
    choose E he using fun x => (hm x).2
    have eq : B = M + E := funext fun x => (he x).2
    unfold test
    rw [eq, blockDiagonal_add]
    exact vanish _ (Exists.intro M (And.intro (fun x => (hm x).1) rfl))
      (blockDiagonal E) (add_errors E (fun x => (he x).1))
  | @insert x s hx ih =>
    intro B ha hb
    let L : X -> Matrix W W (MvPolynomial (Prod W W) F) := fun z =>
      if z = x then Matrix.of (fun i j => MvPolynomial.X (i,j)) else (B z).map MvPolynomial.C
    let q := MvPolynomial.aeval (fun i : Prod (Prod W X) (Prod W X) =>
      blockDiagonal L i.1 i.2) p
    have subst (Y : Matrix W W F) :
        MvPolynomial.eval (fun i : Prod W W => Y i.1 i.2) q = test (Function.update B x Y) := by
      unfold q test
      rw [evaluate_test]
      congr 2
      funext i
      simp only [blockDiagonal_apply]
      split
      next =>
        by_cases same : i.1.2 = x <;> simp [L, same, Function.update]
      next => exact map_zero _
    have result := h x q (by
      intro M hm E he
      rw [subst]
      apply ih
      next =>
        intro z hz
        rw [Function.update_of_ne (by rintro rfl; contradiction)]
        exact ha z (Finset.mem_insert_of_mem hz)
      next =>
        intro z hz
        by_cases e : z = x
        next =>
          subst z
          rw [Function.update_self]
          exact Exists.intro M (And.intro hm (Exists.intro E (And.intro he rfl)))
        next =>
          rw [Function.update_of_ne e]
          exact hb z (by simp [e, hz]))
    rw [subst, <- ha x (Finset.mem_insert_self x s), Function.update_eq_self] at result
    exact result

end
end Matrix.Joint
