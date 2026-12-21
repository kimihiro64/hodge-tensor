/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Recovering a diagonal from labelled samples

Balanced signed sums on the fibers of a label map give an exact diagonal
by character orthogonality. A different observation of the same samples
can be tested for its ability to recover that diagonal. The cost estimate
allows arbitrary column weights and a finite set of exceptional values.
-/

set_option autoImplicit false

namespace Matrix

variable {K J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]

section Characters

variable [Field K]

omit [Fintype J] in
/-- The power sum of a ratio of distinct n-th roots vanishes. No division by
the order of the roots occurs in the diagonal term. -/
theorem sum_pow_ratio_eq_ite {n : Nat} (z : J -> K) (hinj : Function.Injective z)
    (hnz : forall j, Not (z j = 0)) (hz : forall j, z j ^ n = 1) (i j : J) :
    (Finset.range n).sum (fun a => (z i / z j) ^ a) = if i = j then (n : K) else 0 := by
  by_cases h : i = j
  case pos =>
    subst i
    simp [div_self (hnz j)]
  case neg =>
    have hne : Not (z i / z j = 1) := fun h1 => h (hinj ((div_eq_one_iff_eq (hnz j)).mp h1))
    rw [geom_sum_eq hne]
    simp [div_pow, hz, h]

/-- Every label may have several preimages with signed weights. The same
preimage is used for both exponents. -/
theorem sum_weighted_root_pairs (z : J -> K) (hinj : Function.Injective z)
    (hnz : forall j, Not (z j = 0)) (hz : forall j, z j ^ Fintype.card J = 1)
    (label : S -> J) (w : S -> K) (b : K)
    (hw : forall j, (Finset.univ.sum fun s => if label s = j then w s else 0) = b)
    (i j : J) :
    (Finset.univ.sum fun s =>
      ((Finset.range (Fintype.card J)).sum fun a => (z (label s) / z i) ^ a) *
        (if label s = j then w s else 0)) =
      if i = j then (Fintype.card J : K) * b else 0 := by
  calc
    _ = (if i = j then (Fintype.card J : K) else 0) *
        (Finset.univ.sum fun s => if label s = j then w s else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [sum_pow_ratio_eq_ite z hinj hnz hz]
      by_cases h : label s = j <;> simp [h, eq_comm]
    _ = _ := by rw [hw]; split <;> simp

end Characters

variable [NormedField K]

/-- A matrix of deficient rank cannot have small entrywise errors from a
scalar diagonal. This estimate also covers a one-element index set. -/
theorem norm_scalar_le_of_rank_lt (M : Matrix J J K) (b : K) (e : Real)
    (hr : M.rank < Fintype.card J)
    (h : forall i j, Norm.norm ((if i = j then b else 0) - M i j) <= e) :
    Norm.norm b <= (Fintype.card J : Real) * e := by
  by_contra! hlt
  have hd : Not (M.det = 0) := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    let err := fun j => Norm.norm ((if i = j then b else 0) - M i j)
    have hsum := Finset.sum_le_card_nsmul Finset.univ err e (fun j _ => h i j)
    rw [Finset.card_univ, nsmul_eq_mul, <- Finset.sum_erase_add _ err (Finset.mem_univ i)] at hsum
    have he : (Finset.univ.erase i).sum err =
        (Finset.univ.erase i).sum fun j => Norm.norm (M i j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hij := Ne.symm (Finset.mem_erase.mp hj).1
      simp [err, hij]
    rw [he, show err i = Norm.norm (b - M i i) by simp [err]] at hsum
    linarith [norm_le_norm_sub_add b (M i i)]
  have hu := M.rank_of_isUnit ((M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hd))
  exact (Nat.ne_of_lt hr) hu

/-- A sum of fewer than N separated terms cannot approximate a matrix
whose right contraction is close to a nonzero scalar diagonal at N labels.
The norm of the right reader is charged only after its signed contraction. -/
theorem norm_scalar_le_of_factor_approx {T : Type*} [Fintype T]
    (M : Matrix J S K) (W : Matrix S J K) (A : Matrix J T K) (B : Matrix T S K)
    (b : K) {eta tau L : Real} (ht : 0 <= tau)
    (hr : Fintype.card T < Fintype.card J)
    (hW : forall j, (Finset.univ.sum fun s => Norm.norm (W s j)) <= L)
    (hM : forall i j, Norm.norm ((if i = j then b else 0) - (M * W) i j) <= eta)
    (hAB : forall i s, Norm.norm (M i s - (A * B) i s) <= tau) :
    Norm.norm b <= (Fintype.card J : Real) * (eta + tau * L) := by
  apply norm_scalar_le_of_rank_lt (A * B * W)
  case hr =>
    rw [Matrix.mul_assoc]
    exact lt_of_le_of_lt ((rank_mul_le_left _ _).trans A.rank_le_card_width) hr
  intro i j
  rw [<- sub_add_sub_cancel (if i = j then b else 0) ((M * W) i j) ((A * B * W) i j)]
  refine le_trans (norm_add_le _ _) (add_le_add (hM i j) ?_)
  rw [<- Matrix.sub_apply, <- Matrix.sub_mul, Matrix.mul_apply]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hW j) ht)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [norm_mul, Matrix.sub_apply]
  exact mul_le_mul_of_nonneg_right (hAB i s) (norm_nonneg _)

/-- The first h powers cost h dimensions. Each distinct exceptional observation
can be assigned its own dimension, shared by all its occurrences. The functions
may have different values at the exceptions, but must agree on repeated inputs. -/
theorem norm_scalar_le_of_power_approx {E : Type*} [Fintype E]
    (x : S -> K) (tag : S -> Option E) (v : E -> K) (f : J -> K -> K)
    (W : Matrix S J K) (b : K) (h : Nat) (a : J -> Fin h -> K)
    {eta C L r : Real} (hc : 0 <= C) (hr : 0 <= r)
    (hdim : h + Fintype.card E < Fintype.card J)
    (hsmall : forall s, tag s = none -> Norm.norm (x s) <= r)
    (hother : forall s t, tag s = some t -> x s = v t)
    (hW : forall j, (Finset.univ.sum fun s => Norm.norm (W s j)) <= L)
    (hM : forall i j,
      Norm.norm ((if i = j then b else 0) - Finset.univ.sum (fun s => f i (x s) * W s j)) <= eta)
    (htail : forall i z, Norm.norm z <= r ->
      Norm.norm (f i z - Finset.univ.sum (fun t : Fin h => a i t * z ^ t.val)) <=
        C * Norm.norm z ^ h) :
    Norm.norm b <= (Fintype.card J : Real) * (eta + C * r ^ h * L) := by
  classical
  let M : Matrix J S K := Matrix.of fun i s => f i (x s)
  let A : Matrix J (Sum (Fin h) E) K :=
    Matrix.of fun i => Sum.elim (a i) (fun t => f i (v t))
  let B : Matrix (Sum (Fin h) E) S K := Matrix.of fun t s =>
    Sum.elim (fun u : Fin h => if tag s = none then x s ^ u.val else 0)
      (fun e : E => if tag s = some e then 1 else 0) t
  refine norm_scalar_le_of_factor_approx M W A B b (mul_nonneg hc (pow_nonneg hr h))
    (by simpa only [Fintype.card_sum, Fintype.card_fin] using hdim) hW ?_ ?_
  case refine_1 =>
    intro i j
    rw [Matrix.mul_apply]
    exact hM i j
  intro i s
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases hs : tag s with
  | none =>
    have hz := hsmall s hs
    have hp (n : Nat) : Norm.norm (x s) ^ n <= r ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hz (norm_nonneg _) (pow_nonneg hr _)
    simpa [A, M, B, hs] using
      (htail i (x s) hz).trans (mul_le_mul_of_nonneg_left (hp h) hc)
  | some e =>
    simpa [A, M, B, hs, hother s e hs] using mul_nonneg hc (pow_nonneg hr h)

/-- If a scalar observation suffices to recover every label indicator, the
uniform error and the power tails must pay for the common signed fiber sum.
The factor L is the largest total variation inside a single fiber. -/
theorem norm_fiber_sum_le_of_indicator_approx {E : Type*} [Fintype E]
    (x : S -> K) (tag : S -> Option E) (v : E -> K) (f : J -> K -> K)
    (label : S -> J) (w : S -> K) (b : K) (h : Nat) (a : J -> Fin h -> K)
    {eps C L r : Real} (he : 0 <= eps) (hc : 0 <= C) (hr : 0 <= r)
    (hdim : h + Fintype.card E < Fintype.card J)
    (hsmall : forall s, tag s = none -> Norm.norm (x s) <= r)
    (hother : forall s t, tag s = some t -> x s = v t)
    (hw : forall j, (Finset.univ.sum fun s => if label s = j then w s else 0) = b)
    (hL : forall j,
      (Finset.univ.sum fun s => Norm.norm (if label s = j then w s else 0)) <= L)
    (hread : forall i s, Norm.norm ((if i = label s then 1 else 0) - f i (x s)) <= eps)
    (htail : forall i z, Norm.norm z <= r ->
      Norm.norm (f i z - Finset.univ.sum (fun t : Fin h => a i t * z ^ t.val)) <=
        C * Norm.norm z ^ h) :
    Norm.norm b <= (Fintype.card J : Real) * ((eps + C * r ^ h) * L) := by
  let W : Matrix S J K := Matrix.of fun s j => if label s = j then w s else 0
  rw [add_mul eps]
  refine norm_scalar_le_of_power_approx x tag v f W b h a hc hr hdim hsmall hother hL ?_ htail
  intro i j
  have hs : (if i = j then b else 0) =
      Finset.univ.sum (fun s => (if i = label s then 1 else 0) * W s j) := by
    rw [<- hw j]
    by_cases hij : i = j
    case pos =>
      rw [ite_eq_left hij]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hm : label s = j <;> simp [W, hm, hij]
    case neg =>
      rw [ite_eq_right hij]
      symm
      apply Finset.sum_eq_zero
      intro s _
      by_cases hm : label s = j <;> simp [W, hm, hij]
  rw [hs, <- Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hL j) he)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [<- sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hread i s) (norm_nonneg _)

end Matrix
