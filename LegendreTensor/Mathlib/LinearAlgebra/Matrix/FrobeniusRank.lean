/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-sized minors near the identity

For a real matrix within relative Frobenius error e of the identity,
charge the kernel and a maximal minor in one energy estimate. Padding
each missing dimension with a factor of two gives a determinant bound
that does not divide by the surviving rank.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Sum of squares of the entries of a real matrix. -/
def frobeniusSq (B : Matrix m n Real) : Real :=
  Finset.univ.sum fun i => Finset.univ.sum fun j => (B i j)^2

private theorem sum_inj_le {l : Type*} [Fintype l] (u : l -> n)
    (hu : Function.Injective u) (f : n -> Real) (hf : forall i, 0 <= f i) :
    (Finset.univ.sum fun i => f (u i)) <= Finset.univ.sum f := by
  classical
  rw [<- Finset.sum_image hu.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun i => hf i

/-- Selecting distinct rows and columns can only decrease the sum of squares. -/
theorem frobeniusSq_submatrix_le {l k : Type*} [Fintype l] [Fintype k]
    (B : Matrix m n Real) {u : l -> m} {v : k -> n}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (B.submatrix u v).frobeniusSq <= B.frobeniusSq := by
  refine le_trans ?_ (sum_inj_le u hu
    (fun i => Finset.univ.sum fun j => (B i j)^2)
    (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _))
  exact Finset.sum_le_sum fun i _ => sum_inj_le v hv
    (fun j => (B (u i) j)^2) (fun _ => sq_nonneg _)

omit [Fintype m] in
private theorem basis_indices [Finite m] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (w : m -> V) {s : Nat} (h : Module.finrank K (Submodule.span K (Set.range w)) = s) :
    _root_.Exists fun u : Fin s -> m =>
      And (Function.Injective u) (LinearIndependent K (Function.comp w u)) := by
  classical
  have a := exists_linearIndependent' K w
  let j := a.choose_spec.choose
  have ht := a.choose_spec.choose_spec
  let : Fintype m := Fintype.ofFinite m
  let : Fintype a.choose := Fintype.ofInjective j ht.1
  have eq : Fintype.card a.choose = s := by
    rw [<- finrank_span_eq_card ht.2.2, ht.2.1, h]
  let e := (Fintype.equivFinOfCardEq eq).symm
  exact _root_.Exists.intro (Function.comp j e)
    (And.intro (ht.1.comp e.injective) (ht.2.2.comp e e.injective))

omit [Fintype m] in
/-- A nonzero minor of order equal to the rank, with both index maps injective. -/
theorem exists_rank_minor [Finite m] {K : Type*} [Field K] (A : Matrix m n K) :
    _root_.Exists fun u : Fin A.rank -> m => _root_.Exists fun v : Fin A.rank -> n =>
      And (Function.Injective u)
        (And (Function.Injective v) (Not ((A.submatrix u v).det = 0))) := by
  classical
  have a := basis_indices A.row A.rank_eq_finrank_span_row.symm
  let u := a.choose
  let B := A.submatrix u id
  have eq : B.rank = A.rank := by
    rw [B.rank_eq_finrank_span_row,
      finrank_span_eq_card (show LinearIndependent K B.row from a.choose_spec.2),
      Fintype.card_fin]
  have b := basis_indices B.col (B.rank_eq_finrank_span_cols.symm.trans eq)
  let v := b.choose
  let C := A.submatrix u v
  have li : LinearIndependent K C.col := b.choose_spec.2
  have unit : IsUnit C := linearIndependent_cols_iff_isUnit.mp li
  exact _root_.Exists.intro u (_root_.Exists.intro v (And.intro a.choose_spec.1
    (And.intro b.choose_spec.1 (C.isUnit_iff_isUnit_det.mp unit).ne_zero)))

variable [DecidableEq n]

private theorem kernel_bessel (B : Matrix n n Real) (a : Real) :
    a^2 * (Fintype.card n - (B.rank : Real)) <=
      (HSMul.hSMul a (1 : Matrix n n Real) - B).frobeniusSq := by
  let V := LinearMap.ker (toEuclideanLin B)
  let d := Module.finrank Real V
  let e := stdOrthonormalBasis Real V
  let u : Fin d -> EuclideanSpace Real n := fun i => e i
  have ho : Orthonormal Real u := And.intro e.orthonormal.1 e.orthonormal.2
  have hd : B.rank + d = Fintype.card n := by
    rw [rank_eq_finrank_range_toLin B (EuclideanSpace.basisFun n Real).toBasis
      (EuclideanSpace.basisFun n Real).toBasis]
    rw [<- toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.finrank_range_add_finrank_ker (toEuclideanLin B)).trans finrank_euclideanSpace
  have hcard : (Fintype.card n : Real) - B.rank = d := by
    rw [<- hd, Nat.cast_add, add_sub_cancel_left]
  let D : Matrix n n Real := HSMul.hSMul a (1 : Matrix n n Real) - B
  have act (j : Fin d) : toEuclideanLin D (u j) = HSMul.hSMul a (u j) := by
    have hz : toEuclideanLin B (u j) = 0 := (e j).property
    ext i
    have hi := congrArg (fun z => z i) hz
    simp [D, hi]
  have row (i : n) : (Finset.univ.sum fun j => (a * u j i)^2) <=
      (Finset.univ.sum fun k => (D i k)^2) := by
    let r : EuclideanSpace Real n := WithLp.toLp 2 (D i)
    have he (j : Fin d) : inner Real (u j) r = a * u j i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [mulVec, r] using congrArg (fun z => z i) (act j)
    have h := ho.sum_inner_products_le (s := Finset.univ) r
    simp only [he, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq] at h
    exact h
  rw [hcard]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ => row i)
  have norm (j : Fin d) : (Finset.univ.sum fun i => (u j i)^2) = 1 := by
    rw [<- EuclideanSpace.real_norm_sq_eq, ho.norm_eq_one, one_pow]
  rw [Finset.sum_comm]
  simp only [mul_pow, <- Finset.mul_sum, norm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact le_of_eq (mul_comm _ _)

private theorem scaled_sq (B : Matrix n n Real) (a : Real) :
    (HSMul.hSMul a (1 : Matrix n n Real) - B).frobeniusSq =
      (a^2-a) * Fintype.card n + a * (1 - B).frobeniusSq - (a-1) * B.frobeniusSq := by
  have h (i j : n) : ((HSMul.hSMul a (1 : Matrix n n Real) - B) i j)^2 =
      (a^2-a) * (1 : Matrix n n Real) i j +
        a * (((1 : Matrix n n Real) - B) i j)^2 - (a-1) * (B i j)^2 := by
    by_cases he : i = j <;> simp [one_apply, he] <;> ring
  simp only [frobeniusSq, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, <- Finset.mul_sum]
  simp [one_apply]

/-- Simultaneous rank and energy estimates. The zero-error case is included. -/
theorem frobeniusSq_add_rank_loss_le (B : Matrix n n Real) {e : Real}
    (he : 0 <= e) (err : (1 - B).frobeniusSq <= e^2 * Fintype.card n) :
    And ((1-e^2) * Fintype.card n <= (B.rank : Real))
      (B.frobeniusSq + 4 * (Fintype.card n - (B.rank : Real)) <=
        (1+e)^2 * Fintype.card n) := by
  have h1 := kernel_bessel B 1
  rw [scaled_sq] at h1
  have rank : (1-e^2) * Fintype.card n <= (B.rank : Real) := by linarith
  refine And.intro rank ?_
  have nonneg : 0 <= (Fintype.card n : Real) - B.rank :=
    sub_nonneg.mpr (Nat.cast_le.mpr B.rank_le_card_width)
  rcases he.eq_or_lt with z | pos
  next =>
    subst e
    have f : (1 - B).frobeniusSq = 0 :=
      le_antisymm (by simpa using err)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have eq : 1 - B = 0 := by
      ext i j
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i => Finset.univ.sum fun j => ((1 - B) i j)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp f i (Finset.mem_univ _)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp h j (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp hz
    have hb : B.frobeniusSq = Fintype.card n := by
      rw [<- sub_eq_zero.mp eq]
      simp [frobeniusSq, one_apply]
    linarith
  next =>
    have h := kernel_bessel B (1+e)
    rw [scaled_sq] at h
    apply le_of_mul_le_mul_left _ pos
    linarith only [h, mul_le_mul_of_nonneg_left err (show 0 <= 1+e by linarith),
      mul_nonneg (sq_nonneg (1-e)) nonneg]

private theorem product_bound {i : Type*} [Fintype i] (x : i -> Real)
    (hx : forall j, 0 <= x j) {c : Real} (hc : 0 < c)
    (h : Finset.univ.sum x <= Fintype.card i * c) :
    Finset.univ.prod x <= c ^ Fintype.card i := by
  have hs : (Finset.univ.sum fun j => x j / c - 1) <= 0 := by
    rw [Finset.sum_sub_distrib, <- Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sub_nonpos]
    refine le_trans (div_le_div_of_nonneg_right h hc.le) ?_
    rw [mul_div_assoc, div_self hc.ne', mul_one]
  classical
  have aux (t : Finset i) : (t.prod fun j => x j / c) <=
      (t.prod fun j => Real.exp (x j / c - 1)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul
        (by simpa using Real.add_one_le_exp (x a / c - 1))
        ih (Finset.prod_nonneg fun j _ => div_nonneg (hx j) hc.le)
        (Real.exp_pos _).le
  have hp : (Finset.univ.prod fun j => x j / c) <=
      (Finset.univ.prod fun j => Real.exp (x j / c - 1)) := aux _
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, <- Real.exp_sum] at hp
  have hle : Finset.univ.prod x / c ^ Fintype.card i <= 1 :=
    le_trans hp (by simpa using Real.exp_le_exp.mpr hs)
  have mul := mul_le_mul_of_nonneg_right hle (pow_pos hc (Fintype.card i)).le
  rwa [div_eq_mul_inv, mul_assoc, inv_mul_eq_div, div_self (pow_pos hc _).ne',
    mul_one, one_mul] at mul


/-- Use an extra factor of two per omitted dimension in the determinant,
paid for by four units of squared norm. -/
theorem det_padded_le (A : Matrix n n Real) (t : Nat) {c : Real} (hc : 0 < c)
    (h : A.frobeniusSq + 4 * t <= (Fintype.card n + (t : Real)) * c^2) :
    2^t * abs A.det <= c^(Fintype.card n + t) := by
  let H := isHermitian_mul_conjTranspose_self A
  let x : Sum n (Fin t) -> Real := Sum.elim H.eigenvalues (fun _ => 4)
  have hx (j) : 0 <= x j := by
    cases j with
    | inl i => exact eigenvalues_self_mul_conjTranspose_nonneg A i
    | inr i => exact (by norm_num : (0 : Real) <= 4)
  have tr : (Finset.univ.sum H.eigenvalues) = A.frobeniusSq := by
    simpa [trace, diag, mul_apply, frobeniusSq, sq] using H.trace_eq_sum_eigenvalues.symm
  have pr : Finset.univ.prod H.eigenvalues = A.det ^ 2 := by
    simpa [det_mul, sq] using H.det_eq_prod_eigenvalues.symm
  have hs : Finset.univ.sum x <= Fintype.card (Sum n (Fin t)) * c^2 := by
    rw [Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    change Finset.univ.sum H.eigenvalues + (Finset.univ.sum fun _ : Fin t => (4 : Real)) <= _
    rw [tr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm _ 4]
    exact h
  have hp := product_bound x hx (pow_pos hc 2) hs
  rw [Fintype.prod_sum_type, Fintype.card_sum, Fintype.card_fin] at hp
  change Finset.univ.prod H.eigenvalues * (Finset.univ.prod fun _ : Fin t => (4 : Real)) <= _ at hp
  rw [pr, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  apply le_of_sq_le_sq _ (pow_pos hc _).le
  rw [mul_pow, sq_abs, <- pow_mul, Nat.mul_comm t, pow_mul, mul_comm, <- pow_mul c,
    Nat.mul_comm _ 2, pow_mul]
  norm_num
  exact hp

/-- Near the identity one can choose a nonzero rank-sized minor with a
uniform bound that charges all omitted dimensions. -/
theorem exists_padded_minor (B : Matrix n n Real) {e : Real}
    (he : 0 <= e) (err : (1 - B).frobeniusSq <= e^2 * Fintype.card n) :
    And ((1-e^2) * Fintype.card n <= (B.rank : Real))
      (_root_.Exists fun u : Fin B.rank -> n => _root_.Exists fun v : Fin B.rank -> n =>
        And (Not ((B.submatrix u v).det = 0))
          (2^(Fintype.card n - B.rank) * abs (B.submatrix u v).det <=
            (1+e)^Fintype.card n)) := by
  have est := B.frobeniusSq_add_rank_loss_le he err
  have a := B.exists_rank_minor
  let u := a.choose
  let v := a.choose_spec.choose
  have hu : Function.Injective u := a.choose_spec.choose_spec.1
  have hv : Function.Injective v := a.choose_spec.choose_spec.2.1
  have hd : Not ((B.submatrix u v).det = 0) := a.choose_spec.choose_spec.2.2
  refine And.intro est.1 (_root_.Exists.intro u (_root_.Exists.intro v (And.intro hd ?_)))
  have en : (B.submatrix u v).frobeniusSq + 4 * ((Fintype.card n - B.rank : Nat) : Real)
      <= (Fintype.card (Fin B.rank) + ((Fintype.card n - B.rank : Nat) : Real)) * (1+e)^2 := by
    rw [Fintype.card_fin, Nat.cast_sub B.rank_le_card_width]
    linarith only [est.2, B.frobeniusSq_submatrix_le hu hv]
  have h := det_padded_le _ _ (by linarith : 0 < 1+e) en
  rwa [Fintype.card_fin, Nat.add_sub_of_le B.rank_le_card_width] at h

end Matrix

end
