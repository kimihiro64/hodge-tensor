/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring.Basic

/-!
# Two-sided convolution of a Hankel matrix

For a series with coefficients a and a denominator f with constant term one,
write b for the coefficients of their product. The coefficients of
(x b(x) f(y) - y b(y) f(x))/(x-y) have the same leading principal
determinants as the Hankel matrix of a. All computations are finite.
-/

namespace Matrix

variable {R : Type*} [CommRing R]

/-- Coefficients of the divided difference with the two denominators cleared.
The recurrence moves one degree from the first variable to the second. -/
def hankelKernel (f b : Nat -> R) : Nat -> Nat -> R
  | 0, j => f 0 * b j
  | i + 1, j => hankelKernel f b i (j + 1) + f (i + 1) * b j - f (j + 1) * b i

private def shiftedSum (f a : Nat -> R) (i j : Nat) : R :=
  (Finset.range (i + 1)).sum fun p => f (i - p) * a (p + j)

private theorem shiftedSum_succ (f a : Nat -> R) (i j : Nat) :
    shiftedSum f a (i + 1) j = shiftedSum f a i (j + 1) + f (i + 1) * a j := by
  unfold shiftedSum
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_add, Nat.add_right_comm _ 1 j,
    Nat.add_assoc]

/-- Clearing both convolution factors gives the divided difference, entry by entry. -/
theorem hankelKernel_eq_sum (f a b : Nat -> R)
    (i j : Nat) (hb : forall m, m <= i + j ->
      (Finset.range (m + 1)).sum (fun p => f (m - p) * a p) = b m) :
    hankelKernel f b i j =
      (Finset.range (j + 1)).sum fun q =>
        f (j - q) * (Finset.range (i + 1)).sum fun p => f (i - p) * a (p + q) := by
  change _ = (Finset.range (j + 1)).sum fun q => f (j - q) * shiftedSum f a i q
  induction i generalizing j with
  | zero =>
    rw [hankelKernel, <- hb j (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp [shiftedSum, mul_left_comm]
  | succ i ih =>
    have h0 : shiftedSum f a i 0 = b i := by
      simpa [shiftedSum] using hb i (by omega)
    rw [hankelKernel, ih (j + 1) (fun m hm => hb m (by omega)), Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, h0]
    rw [<- hb j (by omega), Finset.mul_sum]
    simp only [shiftedSum_succ, mul_add, Finset.sum_add_distrib]
    simp only [mul_left_comm (f (i + 1))]
    ring

private theorem triangularSum {n : Nat} (f a : Nat -> R) (i : Fin n) :
    (Finset.univ.sum fun p : Fin n =>
      (if p.val <= i.val then f (i.val - p.val) else 0) * a p.val) =
    (Finset.range (i.val + 1)).sum fun p => f (i.val - p) * a p := by
  let g := fun p : Nat => (if p <= i.val then f (i.val - p) else 0) * a p
  change Finset.univ.sum (fun p : Fin n => g p.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have h : (Finset.range (i.val + 1)).sum g = (Finset.range n).sum g := by
    apply Finset.sum_subset (Finset.range_mono i.isLt)
    intro p _ hp
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hp
    simp [hp]
  rw [<- h]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hp
  simp [g, hp]

/-- Both triangular changes have determinant one. No inversion of a positive
degree coefficient or division by the matrix size is needed. -/
theorem det_hankel_eq_det_hankelKernel (f a b : Nat -> R) (hf : f 0 = 1)
    (n : Nat) (hb : forall m, m <= 2 * (n - 1) ->
      (Finset.range (m + 1)).sum (fun p => f (m - p) * a p) = b m) :
    (Matrix.of fun i j : Fin n => a (i.val + j.val)).det =
      (Matrix.of fun i j : Fin n => hankelKernel f b i.val j.val).det := by
  let T := Matrix.of fun i j : Fin n => if j.val <= i.val then f (i.val - j.val) else 0
  let H := Matrix.of fun i j : Fin n => a (i.val + j.val)
  have ht : T.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    exact ite_eq_right (Nat.not_le.mpr hij)
  have hd : T.det = 1 := by
    rw [det_of_isLowerTriangular T ht]
    simp [T, hf]
  have he : T * H * T.transpose =
      Matrix.of fun i j : Fin n => hankelKernel f b i.val j.val := by
    ext i j
    rw [Matrix.of_apply, hankelKernel_eq_sum f a b i.val j.val
      (fun m hm => hb m (by omega)), Matrix.mul_apply]
    let g := fun q => (Finset.range (i.val + 1)).sum fun p => f (i.val - p) * a (p + q)
    refine Eq.trans ?_ (triangularSum f g j)
    apply Finset.sum_congr rfl
    intro q _
    rw [Matrix.transpose_apply, mul_comm, Matrix.mul_apply]
    exact congrArg (fun z => T j q * z) (triangularSum f (fun p => a (p + q.val)) i)
  rw [<- he, det_mul, det_mul, det_transpose, hd, one_mul, mul_one]

section Estimates

variable {K : Type*} [NormedField K]

private theorem prod_le_of_nonneg_bounds {I : Type*} (s : Finset I) (g h : I -> Real)
    (hg : forall i, 0 <= g i) (hle : forall i, g i <= h i) :
    s.prod g <= s.prod h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    exact mul_le_mul (hle x) ih (Finset.prod_nonneg fun i _ => hg i) ((hg x).trans (hle x))

/-- In the determinant expansion every permutation has the same total degree. -/
theorem norm_det_le_of_sum_degree {n : Nat} (M : Matrix (Fin n) (Fin n) K)
    (C r : Real) (hM : forall i j, Norm.norm (M i j) <= C * r ^ (i.val + j.val)) :
    Norm.norm M.det <= n.factorial * (C ^ n * r ^ (n * (n - 1))) := by
  rw [det_apply']
  apply le_trans (norm_sum_le _ _)
  let U := C ^ n * r ^ (n * (n - 1))
  refine le_trans (b := Finset.univ.sum (fun _ : Equiv.Perm (Fin n) => U)) ?_
    (by simp [U, Fintype.card_perm])
  apply Finset.sum_le_sum
  intro s _
  have hs : Norm.norm ((Equiv.Perm.sign s : Int) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
  have he : (Finset.univ.sum fun i => (s i).val + i.val) = n * (n - 1) := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp s Fin.val, <- Nat.mul_two,
      <- Finset.sum_range_id_mul_two]
    exact congrArg (fun k => k * 2) (Fin.sum_univ_eq_sum_range (fun x => x) n)
  rw [norm_mul, hs, one_mul, norm_prod]
  refine le_trans (prod_le_of_nonneg_bounds Finset.univ _ _
    (fun i => norm_nonneg (M (s i) i)) (fun i => hM (s i) i)) ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, he]
  simp [U]

/-- A finite bound on the signed coefficients of x b(x) f(y) - y b(y) f(x)
controls the Hankel determinant, even if a itself has faster coefficient growth. -/
theorem norm_det_hankel_le (f a b : Nat -> K) (hf : f 0 = 1)
    (n : Nat) (hb : forall m, m <= 2 * (n - 1) ->
      (Finset.range (m + 1)).sum (fun p => f (m - p) * a p) = b m)
    (C r : Real) (hC : 0 <= C) (hr : 0 <= r)
    (haxis : forall j, j <= 2 * (n - 1) -> Norm.norm (b j) <= C * r ^ j)
    (hcross : forall i j, i + 1 + j <= 2 * (n - 1) ->
      Norm.norm (f (i + 1) * b j - f (j + 1) * b i) <= C * r ^ (i + 1 + j)) :
    Norm.norm (Matrix.of fun i j : Fin n => a (i.val + j.val)).det <=
      n.factorial * ((n * C) ^ n * r ^ (n * (n - 1))) := by
  have h (i j : Nat) (hij : i + j <= 2 * (n - 1)) :
      Norm.norm (hankelKernel f b i j) <= ((i : Real) + 1) * C * r ^ (i + j) := by
    induction i generalizing j with
    | zero =>
      simpa [hankelKernel, hf] using haxis j (by omega)
    | succ i ih =>
      rw [hankelKernel, add_sub_assoc]
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (ih (j + 1) (by omega)) (hcross i j hij)) ?_
      rw [show i + (j + 1) = i + 1 + j by omega, Nat.cast_succ]
      exact le_of_eq (by ring)
  rw [det_hankel_eq_det_hankelKernel f a b hf n hb]
  apply norm_det_le_of_sum_degree
  intro i j
  rw [Matrix.of_apply]
  refine le_trans (h i.val j.val (by omega)) ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  apply mul_le_mul_of_nonneg_right _ hC
  rw [<- Nat.cast_succ]
  exact Nat.cast_le.mpr i.isLt

/-- Specialization to the logarithmic derivative. The coincident indices in the
signed differences cancel exactly, also in positive characteristic. -/
theorem norm_det_logDerivative_le (f a : Nat -> K) (hf : f 0 = 1)
    (n : Nat) (ha : forall m, m <= 2 * (n - 1) ->
      (Finset.range (m + 1)).sum (fun p => f (m - p) * a p) = ((m : K) + 1) * f (m + 1))
    (C r : Real) (hC : 0 <= C) (hr : 0 <= r)
    (haxis : forall j, j <= 2 * (n - 1) ->
      Norm.norm (((j : K) + 1) * f (j + 1)) <= C * r ^ j)
    (hcross : forall i j, i + 1 + j <= 2 * (n - 1) ->
      Norm.norm (((j : K) - i) * f (i + 1) * f (j + 1)) <= C * r ^ (i + 1 + j)) :
    Norm.norm (Matrix.of fun i j : Fin n => a (i.val + j.val)).det <=
      n.factorial * ((n * C) ^ n * r ^ (n * (n - 1))) := by
  apply norm_det_hankel_le f a (fun m => ((m : K) + 1) * f (m + 1)) hf n ha C r hC hr haxis
  intro i j h
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) (hcross i j h)
  ring

end Estimates

end Matrix
