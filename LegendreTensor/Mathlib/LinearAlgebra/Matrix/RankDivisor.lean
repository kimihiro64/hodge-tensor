/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring.Basic

/-!
# Divisibility of determinants of low-rank perturbations

The rows of a perturbation may carry different factors. Any
nonzero determinant term must select enough of these rows to
compensate for the rank deficit over an ambient field. Diagonal
scaling also detects when a dyadic determinant cost is exact.
Replacement determinants measure the loss in transferring common
divisors of sampled values to a further linear evaluation.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

variable {n A K : Type*} [Fintype n] [DecidableEq n] [CommRing A] [Field K]

private theorem rows_le (f : RingHom A K) (hf : Function.Injective f)
    (C M : Matrix n n A) (t : Finset n) (same : forall i, Membership.mem t i -> M i = C i)
    (hne : Not (M.det = 0)) : t.card <= (C.map f).rank := by
  have hdet : Not ((M.map f).det = 0) := by
    change Not ((f.mapMatrix M).det = 0)
    rw [<- f.map_det]
    exact fun h => hne (hf (h.trans (map_zero f).symm))
  let rows := (C.map f).submatrix (fun i : t => i.val) id
  have indep : LinearIndependent K rows.row := by
    have h := (linearIndependent_rows_of_det_ne_zero hdet).comp
      (fun i : t => i.val) Subtype.val_injective
    have he : rows.row = fun i : t => (M.map f) i.val := by
      funext i j
      change f (C i.val j) = f (M i.val j)
      rw [same i.val i.property]
    rw [he]
    exact h
  have eq : rows.rank = t.card := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card indep, Fintype.card_coe]
  rw [<- eq]
  exact rank_submatrix_le _ _ _

/-- It suffices to check divisibility of the products indexed by
    subsets large enough to cover the missing rank. -/
theorem dvd_det_add_rows (f : RingHom A K) (hf : Function.Injective f)
    (C N : Matrix n n A) (d : n -> A) (z : A)
    (hz : forall t : Finset n, Fintype.card n - (C.map f).rank <= t.card ->
      Dvd.dvd z (t.prod d)) :
    Dvd.dvd z (C + Matrix.of (fun i j => d i * N i j)).det := by
  let D : MultilinearMap A (fun _ : n => n -> A) A :=
    detRowAlternating.toMultilinearMap
  rw [add_comm]
  change Dvd.dvd z (D ((fun i => HSMul.hSMul (d i) (N i)) + (fun i => C i)))
  rw [D.map_add_univ]
  apply Finset.dvd_sum
  intro t _
  let M : n -> n -> A := t.piecewise (fun i => N i) (fun i => C i)
  have eq : t.piecewise (fun i => HSMul.hSMul (d i) (N i)) (fun i => C i) =
      t.piecewise (fun i => HSMul.hSMul (d i) (M i)) (fun i => M i) := by
    funext i
    by_cases hi : Membership.mem t i
    case pos => simp only [M, Finset.piecewise, ite_eq_left hi]
    case neg => simp only [M, Finset.piecewise, ite_eq_right hi]
  rw [eq, D.map_piecewise_smul d M t, smul_eq_mul]
  change Dvd.dvd z (t.prod d * (Matrix.of M).det)
  by_cases h : (Matrix.of M).det = 0
  case pos =>
    rw [h, mul_zero]
    exact dvd_zero _
  have same (i : n) (hi : Membership.mem (Finset.univ \ t) i) : M i = C i := by
    have hn := (Finset.mem_sdiff.mp hi).2
    simp only [M, Finset.piecewise, ite_eq_right hn]
  have bound := rows_le f hf C (Matrix.of M) _ same h
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at bound
  exact dvd_mul_of_dvd_left (hz t (by omega)) _

/-- A rank deficit of k gives k factors of the modulus in the
    determinant. The assertion includes empty matrices. -/
theorem pow_dvd_det_add_smul (f : RingHom A K) (hf : Function.Injective f)
    (C N : Matrix n n A) (d : A) {r : Nat} (hr : (C.map f).rank <= r) :
    Dvd.dvd (d ^ (Fintype.card n - r)) (C + HSMul.hSMul d N).det := by
  refine dvd_det_add_rows f hf C N (fun _ => d) _ ?_
  intro t ht
  rw [Finset.prod_const]
  exact pow_dvd_pow _ (Nat.le_trans (Nat.sub_le_sub_left hr _) ht)

/-- Exact common-divisor criterion for an arbitrary row profile.
    The rank assumption is the only restriction on the first
    matrix. Diagonal choices realize every required product. -/
theorem dvd_det_add_rows_iff (f : RingHom A K) (hf : Function.Injective f)
    (d : n -> A) (z : A) (r : Nat) :
    (forall C N : Matrix n n A, (C.map f).rank <= r ->
      Dvd.dvd z (C + Matrix.of (fun i j => d i * N i j)).det) <->
    forall t : Finset n, Fintype.card n - r <= t.card -> Dvd.dvd z (t.prod d) := by
  constructor
  case mp =>
    intro h t ht
    let C := Matrix.diagonal (fun i => if Membership.mem t i then (0 : A) else 1)
    let N := Matrix.diagonal (fun i => if Membership.mem t i then (1 : A) else 0)
    have hr : (C.map f).rank <= r := by
      refine le_trans (rank_le_card_of_support_subset _ (Finset.univ \ t) ?_) ?_
      next =>
        intro i hi
        apply Finset.mem_sdiff.mpr
        refine And.intro (Finset.mem_univ i) ?_
        intro hmem
        apply hi
        funext j
        change f (C i j) = 0
        simp only [C, diagonal_apply, ite_eq_left hmem, ite_self, _root_.map_zero]
      next =>
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        omega
    have eq : C + Matrix.of (fun i j => d i * N i j) =
        Matrix.diagonal (fun i => if Membership.mem t i then d i else 1) := by
      ext i j
      by_cases e : i = j
      case neg => simp only [C, N, add_apply, of_apply, diagonal_apply_ne _ e, mul_zero, add_zero]
      case pos =>
        subst j
        simp only [C, N, add_apply, of_apply, diagonal_apply_eq]
        by_cases hit : Membership.mem t i
        case pos => rw [ite_eq_left hit, ite_eq_left hit, ite_eq_left hit, mul_one, zero_add]
        case neg => rw [ite_eq_right hit, ite_eq_right hit, ite_eq_right hit, mul_zero, add_zero]
    have a := h C N hr
    rw [eq, det_diagonal, Finset.prod_ite_mem, Finset.univ_inter] at a
    exact a
  case mpr =>
    intro h C N hr
    exact dvd_det_add_rows f hf C N d z
      (fun t ht => h t (le_trans (Nat.sub_le_sub_left hr _) ht))

/-- For a common modulus the full rank-deficit power is optimal
    among all universal divisors, including for rank bounds above
    the matrix size. -/
theorem dvd_det_add_smul_iff (f : RingHom A K) (hf : Function.Injective f)
    (d z : A) (r : Nat) :
    (forall C N : Matrix n n A, (C.map f).rank <= r ->
      Dvd.dvd z (C + HSMul.hSMul d N).det) <->
    Dvd.dvd z (d ^ (Fintype.card n - r)) := by
  constructor
  case mp =>
    intro h
    have box := Finset.exists_subset_card_eq
      (show Fintype.card n - r <= (Finset.univ : Finset n).card by
        rw [Finset.card_univ]
        exact Nat.sub_le _ _)
    have a := (dvd_det_add_rows_iff f hf (fun _ : n => d) z r).mp h box.choose
      box.choose_spec.2.ge
    rwa [Finset.prod_const, box.choose_spec.2] at a
  case mpr =>
    intro h C N hr
    exact dvd_trans h (pow_dvd_det_add_smul f hf C N d hr)

/-- A nonzero minor retains a quantitative lower bound when the
    first summand has a common denominator and the second summand
    is integral and divisible. The form without division works for
    all rank bounds, even if r exceeds the size of this minor. -/
theorem modulus_pow_le_det [LinearOrder K] [IsStrictOrderedRing K]
    (Z G : Matrix n n K) {a d r : Nat} (ha : 0 < a) (hd : 0 < d)
    (den : forall i j, Exists fun c : Int => (a : K) * Z i j = c)
    (high : forall i j, Exists fun c : Int => G i j = (d : K) * c)
    (hr : Z.rank <= r) (hne : Not ((Z + G).det = 0)) :
    (d : K) ^ Fintype.card n <= ((a : K) * d) ^ r * abs (Z + G).det := by
  let C : Matrix n n Int := Matrix.of (fun i j => (den i j).choose)
  let N : Matrix n n Int := Matrix.of (fun i j => (high i j).choose)
  let B := C + HSMul.hSMul ((a * d : Nat) : Int) N
  let f := Int.castRingHom K
  have hC : C.map f = HSMul.hSMul (a : K) Z := by
    ext i j
    exact (den i j).choose_spec.symm
  have rankC : (C.map f).rank <= r := by
    rw [hC, smul_eq_mul_diagonal]
    exact le_trans (rank_mul_le_left _ _) hr
  have hB : B.map f = HSMul.hSMul (a : K) (Z + G) := by
    ext i j
    change ((C i j + ((a*d : Nat) : Int) * N i j : Int) : K) =
      (a : K) * (Z i j + G i j)
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_add,
      mul_assoc, (high i j).choose_spec, (den i j).choose_spec]
    rfl
  have cast : (B.det : K) = (a : K)^Fintype.card n * (Z + G).det := by
    change f B.det = _
    rw [f.map_det]
    change (B.map f).det = _
    rw [hB, det_smul]
  have ap : 0 < (a : K)^Fintype.card n := pow_pos (Nat.cast_pos.mpr ha) _
  have nz : Not (B.det = 0) := by
    intro h
    apply mul_ne_zero ap.ne' hne
    rw [<- cast, h, Int.cast_zero]
  have dv : Dvd.dvd (((a*d : Nat) : Int) ^ (Fintype.card n - r)) B.det :=
    pow_dvd_det_add_smul f Int.cast_injective C N _ rankC
  have low := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr dv)
  have bound := (Int.cast_le (R := K)).mpr low
  rw [Int.cast_pow, Int.cast_natCast, Int.cast_abs, cast, abs_mul, abs_of_pos ap] at bound
  have up := Nat.pow_le_pow_right (Nat.mul_pos ha hd)
    (show Fintype.card n <= r + (Fintype.card n - r) by omega)
  have up' : (((a*d)^Fintype.card n : Nat) : K) <= (((a*d)^(r + (Fintype.card n-r)) : Nat) : K) :=
    Nat.cast_le.mpr up
  rw [Nat.cast_pow, Nat.cast_pow, pow_add] at up'
  have res := le_trans up' (mul_le_mul_of_nonneg_left bound
    (pow_pos (Nat.cast_pos.mpr (Nat.mul_pos ha hd)) _).le)
  rw [Nat.cast_mul, mul_pow _ _ (Fintype.card n), mul_left_comm _ _ (abs _)] at res
  exact le_of_mul_le_mul_left res ap

/-- Two-error minor bound with the exact dyadic charges. It also
    holds for any positive integer base. The rows
    and columns need not use the same index map. -/
theorem pow_le_abs_det_submatrix [LinearOrder K] [IsStrictOrderedRing K]
    {m p : Type*} [Fintype p] (Z G : Matrix m p K) {b q r base : Nat} (hbase : 0 < base)
    (den : forall i j, Exists fun c : Int => (base : K)^b * Z i j = c)
    (high : forall i j, Exists fun c : Int => G i j = (base : K)^q * c)
    (hr : Z.rank <= r) (u : n -> m) (v : n -> p)
    (hne : Not (((Z + G).submatrix u v).det = 0)) :
    (base : K) ^ (q * Fintype.card n) <=
      (base : K) ^ ((b+q) * r) * abs ((Z + G).submatrix u v).det := by
  have hden (i j : n) :
      Exists fun c : Int => ((base^b : Nat) : K) * Z.submatrix u v i j = c := by
    rw [Nat.cast_pow]
    exact den _ _
  have hhigh (i j : n) :
      Exists fun c : Int => G.submatrix u v i j = ((base^q : Nat) : K) * c := by
    rw [Nat.cast_pow]
    exact high _ _
  have h := modulus_pow_le_det (Z.submatrix u v) (G.submatrix u v)
    (Nat.pow_pos hbase) (Nat.pow_pos hbase) hden hhigh
    (le_trans (Z.rank_submatrix_le u v) hr) hne
  rw [Nat.cast_pow, Nat.cast_pow, <- pow_add, <- pow_mul, <- pow_mul] at h
  exact h

/-- If row and column scalings leave an integral matrix reducing to the
identity modulo two, their total exponent is exact over the rationals. -/
theorem det_scaled_eq_odd (M : Matrix n n K) (r c : n -> Nat)
    (A : Matrix n n Int)
    (hs : forall i j, (2 : K) ^ (r i + c j) * M i j = (A i j : K))
    (hu : A.map (Int.castRingHom (ZMod 2)) = 1) :
    Exists fun z : Int => And ((z : ZMod 2) = 1)
      ((2 : K) ^ Finset.sum Finset.univ (fun i => r i + c i) * M.det = (z : K)) := by
  refine Exists.intro A.det ?_
  constructor
  case left =>
    change (Int.castRingHom (ZMod 2)) A.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hu, det_one]
  case right =>
    let B := Matrix.of fun i j => (2 : K) ^ c j * M i j
    have hm : A.map (Int.castRingHom K) = Matrix.of (fun i j => (2 : K) ^ r i * B i j) := by
      ext i j
      change (A i j : K) = (2 : K) ^ r i * ((2 : K) ^ c j * M i j)
      rw [<- hs, pow_add, mul_assoc]
    change _ = (Int.castRingHom K) A.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, det_mul_column, det_mul_row,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      Finset.sum_add_distrib, pow_add, mul_assoc]

/-- For a Hankel sequence with denominator exponent b+k^2 and odd
numerators at even indices, every leading determinant has an exact
dyadic exponent. Off the diagonal the cleared entries are even. -/
theorem det_hankel_quadratic_denominator (y : Nat -> K) (u : Nat -> Int) (b N : Nat)
    (hy : forall k, (2 : K) ^ (b + k ^ 2) * y k = (u k : K))
    (hu : forall i : Nat, (u (i + i) : ZMod 2) = 1) :
    Exists fun z : Int => And ((z : ZMod 2) = 1)
      ((2 : K) ^ Finset.sum Finset.univ (fun i : Fin N => b + 4 * i.val ^ 2) *
        (Matrix.of (fun i j : Fin N => y (i.val + j.val))).det = (z : K)) := by
  let gap (i j : Nat) := (i - j + (j - i)) ^ 2
  have cost (i j : Nat) :
      b + 2 * i ^ 2 + 2 * j ^ 2 = gap i j + (b + (i + j) ^ 2) := by
    unfold gap
    rcases le_total i j with h | h
    case inl =>
      refine Exists.elim (Nat.exists_eq_add_of_le h) (fun k hk => ?_)
      rw [Nat.sub_eq_zero_of_le h, hk, Nat.add_sub_cancel_left]
      ring
    case inr =>
      refine Exists.elim (Nat.exists_eq_add_of_le h) (fun k hk => ?_)
      rw [Nat.sub_eq_zero_of_le h, hk, Nat.add_sub_cancel_left]
      ring
  let A := Matrix.of fun i j : Fin N =>
    (2 : Int) ^ gap i.val j.val * u (i.val + j.val)
  have same (i : Fin N) :
      b + 4 * i.val ^ 2 = b + 2 * i.val ^ 2 + 2 * i.val ^ 2 := by ring
  simp_rw [same]
  refine det_scaled_eq_odd _ (fun i : Fin N => b + 2 * i.val ^ 2)
    (fun i : Fin N => 2 * i.val ^ 2) A ?_ ?_
  next =>
    intro i j
    dsimp only [A, of_apply]
    rw [cost, pow_add, mul_assoc, hy, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  next =>
    ext i j
    change (((2 : Int) ^ gap i.val j.val * u (i.val + j.val) : Int) : ZMod 2) =
      (1 : Matrix (Fin N) (Fin N) (ZMod 2)) i j
    by_cases h : i = j
    case pos =>
      subst j
      simp [gap, hu]
    case neg =>
      have hn : Not (i.val = j.val) := fun he => h (Fin.ext he)
      have hp : Not (gap i.val j.val = 0) := by
        unfold gap
        exact Nat.ne_of_gt (Nat.pow_pos (by omega))
      have hz : (2 : ZMod 2) = 0 := by exact ZMod.natCast_self 2
      rw [one_apply_ne h, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hz,
        zero_pow hp, zero_mul]

/-- Evaluation from a square array of samples without dividing by its determinant.
The identity also holds for a singular array. -/
theorem det_mul_dotProduct_eq_sum_updateRow (M : Matrix n n A) (z x : n -> A) :
    M.det * dotProduct z x =
      Finset.sum Finset.univ (fun i => (M.updateRow i z).det * M.mulVec x i) := by
  have h := M.transpose.mulVec_cramer z
  rw [mulVec_transpose, det_transpose] at h
  have h' := dotProduct_mulVec (M.transpose.cramer z) M x
  rw [h, smul_dotProduct, smul_eq_mul] at h'
  simpa only [dotProduct, cramer_transpose_apply] using h'.symm

private theorem dvd_updateRow_of_dvd_dotProduct_det (M : Matrix n n A) (z : n -> A) (t : A)
    (h : forall x : n -> A, (forall i, Dvd.dvd M.det (M.mulVec x i)) ->
      Dvd.dvd M.det (t * dotProduct z x)) (i : n) :
    Dvd.dvd M.det (t * (M.updateRow i z).det) := by
  have hx := h (M.cramer (Pi.single i 1)) (by
    intro j
    rw [mulVec_cramer, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _)
  rw [cramer_eq_adjugate_mulVec, <- dotProduct_transpose_mulVec,
    adjugate_transpose, <- cramer_eq_adjugate_mulVec, single_one_dotProduct,
    cramer_transpose_apply] at hx
  exact hx

omit [DecidableEq n] in
private theorem dvd_dotProduct_of_vecMul (M : Matrix n n A) (z : n -> A) (t : A)
    (hb : Exists fun b : n -> A => vecMul b M = HSMul.hSMul t z)
    (q : A) (x : n -> A) (hx : forall i, Dvd.dvd q (M.mulVec x i)) :
    Dvd.dvd q (t * dotProduct z x) := by
  refine Exists.elim hb (fun b h => ?_)
  rw [<- smul_eq_mul, <- smul_dotProduct, <- h, <- dotProduct_mulVec]
  apply Finset.dvd_sum
  exact fun i _ => dvd_mul_of_dvd_right (hx i) _

/-- The row multipliers that allow integral reconstruction are precisely those
clearing all the replacement determinants. -/
theorem exists_vecMul_iff_dvd_updateRow (M : Matrix n n A) (z : n -> A) (t : A)
    (hdet : IsLeftRegular M.det) :
    (Exists fun b : n -> A => vecMul b M = HSMul.hSMul t z) <->
      forall i, Dvd.dvd M.det (t * (M.updateRow i z).det) := by
  constructor
  next =>
    intro hb
    exact dvd_updateRow_of_dvd_dotProduct_det M z t (dvd_dotProduct_of_vecMul M z t hb _)
  next =>
    intro h
    choose b hb using h
    have he : HSMul.hSMul t (M.transpose.cramer z) = HSMul.hSMul M.det b := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, cramer_transpose_apply, hb]
    have ht := congrArg (fun v => vecMul v M) he.symm
    rw [smul_vecMul, smul_vecMul,
      <- M.mulVec_transpose (M.transpose.cramer z),
      mulVec_cramer, det_transpose,
      smul_comm t M.det] at ht
    refine Exists.intro b ?_
    funext i
    apply hdet
    exact congrFun ht i

/-- The replacement determinants test simultaneous propagation of all divisors.
For each failed test a column of the adjugate witnesses the failure. -/
theorem forall_dvd_dotProduct_iff_dvd_updateRow (M : Matrix n n A) (z : n -> A) (t : A)
    (hdet : IsLeftRegular M.det) :
    (forall (q : A) (x : n -> A), (forall i, Dvd.dvd q (M.mulVec x i)) ->
      Dvd.dvd q (t * dotProduct z x)) <->
      forall i, Dvd.dvd M.det (t * (M.updateRow i z).det) := by
  constructor
  next => exact fun h => dvd_updateRow_of_dvd_dotProduct_det M z t (h M.det)
  next =>
    intro h
    exact dvd_dotProduct_of_vecMul M z t ((M.exists_vecMul_iff_dvd_updateRow z t hdet).mpr h)

/-- A single modulus, the determinant, tests whether a multiplier transports
every common divisor of the samples to the target evaluation. -/
theorem forall_dvd_dotProduct_iff_det (M : Matrix n n A) (z : n -> A) (t : A)
    (hdet : IsLeftRegular M.det) :
    (forall (q : A) (x : n -> A), (forall i, Dvd.dvd q (M.mulVec x i)) ->
      Dvd.dvd q (t * dotProduct z x)) <->
    (forall x : n -> A, (forall i, Dvd.dvd M.det (M.mulVec x i)) ->
      Dvd.dvd M.det (t * dotProduct z x)) := by
  constructor
  next => exact fun h => h M.det
  next =>
    intro h
    apply (M.forall_dvd_dotProduct_iff_dvd_updateRow z t hdet).mpr
    exact dvd_updateRow_of_dvd_dotProduct_det M z t h

end Matrix

end
