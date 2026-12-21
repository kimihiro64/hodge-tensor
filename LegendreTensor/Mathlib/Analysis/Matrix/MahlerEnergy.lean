/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Analysis.Matrix.Hankel
import LegendreTensor.Mathlib.Analysis.Matrix.HankelRecurrence
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Tactic.Linarith

/-!
# Coefficient bounds from the Mahler measure of a determinant

A polynomial matrix with nonzero determinant has squared coefficient
norm at least the number of rows plus twice the log Mahler measure of
its determinant. Applying the bound after triangular convolution keeps
the arithmetic condition on a Hankel determinant while measuring the
smaller coefficients of the divided difference.
-/

set_option autoImplicit false

open Polynomial Real

namespace Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A trace bound for the squared modulus of a complex determinant. -/
theorem norm_det_sq_le_exp (M : Matrix I I Complex) :
    Norm.norm M.det ^ 2 <= Real.exp
      ((Finset.univ.sum fun i => Finset.univ.sum fun j => Norm.norm (M i j) ^ 2)
        - Fintype.card I) := by
  let B := M * M.conjTranspose
  have hb : IsHermitian B := isHermitian_mul_conjTranspose_self M
  have he (i : I) : 0 <= hb.eigenvalues i :=
    eigenvalues_self_mul_conjTranspose_nonneg M i
  have hd : Norm.norm M.det ^ 2 = Finset.univ.prod hb.eigenvalues := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    refine Eq.trans ?_ hb.det_eq_prod_eigenvalues
    simp [B, det_mul, det_conjTranspose, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht : (Finset.univ.sum fun i => Finset.univ.sum fun j => Norm.norm (M i j) ^ 2) =
      Finset.univ.sum hb.eigenvalues := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    refine Eq.trans ?_ hb.trace_eq_sum_eigenvalues
    simp [B, trace, mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hd, ht]
  have hprod (S : Finset I) : S.prod hb.eigenvalues <=
      S.prod (fun i => Real.exp (hb.eigenvalues i - 1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hi' : hb.eigenvalues i <= Real.exp (hb.eigenvalues i - 1) := by
        linarith [Real.add_one_le_exp (hb.eigenvalues i - 1)]
      exact mul_le_mul hi' ih (Finset.prod_nonneg fun j _ => he j) (Real.exp_pos _).le
  simpa only [<- Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using hprod Finset.univ

private theorem log_det_bound (M : Matrix I I Complex) :
    2 * Real.log (Norm.norm ((Real.exp ((Fintype.card I : Real) / 2) : Complex) * M.det)) <=
      Finset.univ.sum fun i => Finset.univ.sum fun j => Norm.norm (M i j) ^ 2 := by
  by_cases h : M.det = 0
  case pos =>
    simp only [h, mul_zero, norm_zero, Real.log_zero]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hp := norm_pos_iff.mpr h
  have hl := Real.log_le_log (pow_pos hp 2) M.norm_det_sq_le_exp
  rw [Real.log_exp, Real.log_pow] at hl
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  simp only [Nat.cast_ofNat] at hl
  linarith

/-- Lower bound on the sum of squared coefficient norms in terms of the
logarithmic Mahler measure. No integrality is required of the entries. -/
theorem card_add_log_mahler_le_sum_sq_coeff (M : Matrix I I (Polynomial Complex))
    (h : Not (M.det = 0)) :
    (Fintype.card I : Real) + 2 * M.det.logMahlerMeasure <=
      Finset.univ.sum fun i => Finset.univ.sum fun j =>
        (M i j).support.sum fun r => Norm.norm ((M i j).coeff r) ^ 2 := by
  let s : Real := Real.exp ((Fintype.card I : Real) / 2)
  have hs : 0 < s := Real.exp_pos _
  let p := Polynomial.C (s : Complex) * M.det
  have he : (Fintype.card I : Real) + 2 * M.det.logMahlerMeasure =
      2 * p.logMahlerMeasure := by
    dsimp only [p]
    rw [Polynomial.logMahlerMeasure_C_mul (by exact_mod_cast hs.ne') h, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
    have ht : Real.log s = (Fintype.card I : Real) / 2 := Real.log_exp _
    linarith
  let E (i j : I) (z : Complex) : Real := Norm.norm ((M i j).eval z) ^ 2
  have hE (i j : I) : Continuous (E i j) :=
    ((M i j).continuous.norm).pow 2
  have hrow (i : I) : Continuous (fun z => Finset.univ.sum fun j => E i j z) :=
    continuous_finsetSum _ fun j _ => hE i j
  have hall : Continuous (fun z => Finset.univ.sum fun i =>
      Finset.univ.sum fun j => E i j z) := continuous_finsetSum _ fun i _ => hrow i
  rw [he, Polynomial.logMahlerMeasure_def]
  let logP (z : Complex) := Real.log (Norm.norm (p.eval z))
  have hi : CircleIntegrable logP 0 1 := by
    rw [circleIntegrable_def]
    exact p.intervalIntegrable_mahlerMeasure
  have cmp : circleAverage (fun z => 2 * logP z) 0 1 <=
      circleAverage (fun z => Finset.univ.sum fun i =>
        Finset.univ.sum fun j => E i j z) 0 1 := by
    refine circleAverage_mono (hi.const_fun_smul (a := (2 : Real)))
      hall.continuousOn.circleIntegrable' ?_
    intro z _
    have hg := log_det_bound ((Polynomial.evalRingHom z).mapMatrix M)
    rw [<- RingHom.map_det] at hg
    simpa [logP, p, E, Polynomial.eval_mul, s] using hg
  rw [circleAverage_fun_sum (fun i _ => (hrow i).continuousOn.circleIntegrable')] at cmp
  have h2 : circleAverage (fun z => 2 * logP z) 0 1 =
      2 * circleAverage logP 0 1 :=
    circleAverage_fun_smul (a := (2 : Real)) (f := logP)
  rw [h2] at cmp
  apply le_trans cmp
  apply Finset.sum_le_sum
  intro i _
  rw [circleAverage_fun_sum (fun j _ => (hE i j).continuousOn.circleIntegrable')]
  exact Finset.sum_le_sum fun j _ => le_of_eq (M i j).sum_sq_norm_coeff_eq_circleAverage.symm

/-- A determinant whose leading coefficient has norm at least one
forces at least one unit of squared coefficient norm per row. -/
theorem card_le_sum_sq_coeff_of_leadingCoeff (M : Matrix I I (Polynomial Complex))
    (h : 1 <= Norm.norm M.det.leadingCoeff) :
    (Fintype.card I : Real) <=
      Finset.univ.sum fun i => Finset.univ.sum fun j =>
        (M i j).support.sum fun r => Norm.norm ((M i j).coeff r) ^ 2 := by
  have hn : Not (M.det = 0) := by
    intro hd
    simp [hd] at h
    exact one_pos.not_ge h
  have hlog : 0 <= M.det.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_nonneg (h.trans M.det.leadingCoeff_le_mahlerMeasure)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hlog))
    (card_add_log_mahler_le_sum_sq_coeff M hn)

/-- The leading coefficient gap belongs to the unmodified Hankel determinant.
The strict coefficient bound can be checked on the cleared kernel, even when
its coefficients are nonintegral. -/
theorem det_hankel_eq_zero_of_sum_sq_coeff
    (f a b : Nat -> Polynomial Complex) (hf : f 0 = 1) (n : Nat)
    (hb : forall m, m <= 2 * (n - 1) ->
      (Finset.range (m + 1)).sum (fun p => f (m - p) * a p) = b m)
    (hgap : let D := (Matrix.of fun i j : Fin n => a (i.val + j.val)).det
            Not (D = 0) -> 1 <= Norm.norm D.leadingCoeff)
    (hsmall : (Finset.univ.sum fun i : Fin n => Finset.univ.sum fun j : Fin n =>
      let q := hankelKernel f b i.val j.val
      q.support.sum fun r => Norm.norm (q.coeff r) ^ 2) < n) :
    (Matrix.of fun i j : Fin n => a (i.val + j.val)).det = 0 := by
  by_contra hne
  have hbound := hgap hne
  rw [det_hankel_eq_det_hankelKernel f a b hf n hb] at hbound
  have lower := card_le_sum_sq_coeff_of_leadingCoeff _ hbound
  rw [Fintype.card_fin] at lower
  exact hsmall.not_ge lower

/-- A finite polynomial encoding may change with the order n. It must
preserve the leading determinant whenever it is nonzero. Clearing the
convolution on the encoded coefficients with squared norm below n then
forces a polynomial denominator for the original, fixed series over K. -/
theorem powerSeries_quotient_of_hankel_energy {R K : Type*} [CommRing R] [Field K]
    (a : Nat -> R) (toK : RingHom R K) (N : Nat)
    (encode : Nat -> RingHom R (Polynomial Complex))
    (f b : Nat -> Nat -> Polynomial Complex)
    (hf : forall n, N <= n -> f n 0 = 1)
    (hb : forall n, N <= n -> forall m, m <= 2 * (n - 1) ->
      (Finset.range (m + 1)).sum (fun p => f n (m - p) * encode n (a p)) = b n m)
    (hgap : forall n, N <= n ->
      let D := (Matrix.of fun i j : Fin n => a (i.val + j.val)).det
      Not (D = 0) -> 1 <= Norm.norm (encode n D).leadingCoeff)
    (hsmall : forall n, N <= n ->
      (Finset.univ.sum fun i : Fin n => Finset.univ.sum fun j : Fin n =>
        let q := hankelKernel (f n) (b n) i.val j.val
        q.support.sum fun r => Norm.norm (q.coeff r) ^ 2) < n) :
    _root_.Exists fun Q : Polynomial K => And (Q.coeff 0 = 1)
      (_root_.Exists fun P : Polynomial K =>
        (Q : PowerSeries K) * PowerSeries.mk (fun j => toK (a j)) = P) := by
  apply powerSeries_quotient_of_eventual_hankel_zero _ N
  intro n hn
  let A := Matrix.of fun i j : Fin n => a (i.val + j.val)
  change (toK.mapMatrix A).det = 0
  rw [<- RingHom.map_det]
  suffices h : A.det = 0 by rw [h, map_zero]
  by_contra hne
  have hbound : 1 <= Norm.norm (encode n A.det).leadingCoeff := hgap n hn hne
  rw [RingHom.map_det] at hbound
  have hde := det_hankel_eq_zero_of_sum_sq_coeff (f n) (fun p => encode n (a p)) (b n)
    (hf n hn) n (hb n hn) (fun _ => hbound) (hsmall n hn)
  change ((encode n).mapMatrix A).det = 0 at hde
  rw [hde, Polynomial.leadingCoeff_zero, norm_zero] at hbound
  exact one_pos.not_ge hbound

end Matrix
