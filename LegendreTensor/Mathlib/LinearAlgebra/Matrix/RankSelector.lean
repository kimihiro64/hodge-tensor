/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.ParameterPrecision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# One polynomial for a choice of ranks

Compress each matrix between two generic matrices, reusing the
same letters across all tests. Distinct terms in the final sum
have separate weights. Nonvanishing refers to a polynomial, even
over a finite field. For affine matrix pencils we also bound the
degree needed to detect a rank drop by the rank of the moving part.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

open MvPolynomial

local notation "Letters" => Sum (Prod Nat Nat) (Prod Nat Nat)

variable {m n t : Nat} {R K : Type*} [CommRing R] [Field K]

/-- All indices use initial segments of the same two arrays of
variables. The chosen rows and columns need not be fixed in advance. -/
def minorTest (A : Matrix (Fin m) (Fin n) R) (r : Nat) :
    MvPolynomial Letters R :=
  let L : Matrix (Fin r) (Fin m) (MvPolynomial Letters R) :=
    Matrix.of fun i j => X (Sum.inl (i.val, j.val))
  let U : Matrix (Fin n) (Fin r) (MvPolynomial Letters R) :=
    Matrix.of fun i j => X (Sum.inr (i.val, j.val))
  (L * A.map C * U).det

/-- Nonvanishing gives a lower bound over the original field. -/
theorem le_rank_of_minorTest (A : Matrix (Fin m) (Fin n) K)
    (r : Nat) (nz : Not (minorTest A r = 0)) : r <= A.rank := by
  let P := MvPolynomial Letters K
  let f := algebraMap P (FractionRing P)
  let L : Matrix (Fin r) (Fin m) P := Matrix.of fun i j => X (Sum.inl (i.val, j.val))
  let U : Matrix (Fin n) (Fin r) P := Matrix.of fun i j => X (Sum.inr (i.val, j.val))
  let M := L * A.map C * U
  have h : Not ((M.map f).det = 0) := by
    intro z
    apply nz
    apply IsFractionRing.injective P (FractionRing P)
    have det : f M.det = (M.map f).det := f.map_det M
    exact det.trans (z.trans (map_zero f).symm)
  have b := rank_specialize_le A (RingHom.id K) Function.injective_id (f.comp C)
  have bd : ((A.map C).map f).rank <= A.rank := b
  have eq := rank_of_det_ne_zero h
  rw [Fintype.card_fin] at eq
  rw [<- eq]
  unfold M
  rw [Matrix.map_mul, Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans bd)

/-- A single nonzero minor can be selected by specializing the
two arrays to coordinate projections. -/
theorem minorTest_of_minor (A : Matrix (Fin m) (Fin n) R)
    (r : Nat) (u : Fin r -> Fin m) (v : Fin r -> Fin n)
    (nz : Not ((A.submatrix u v).det = 0)) : Not (minorTest A r = 0) := by
  let L : Matrix (Fin r) (Fin m) (MvPolynomial Letters R) :=
    Matrix.of fun i j => X (Sum.inl (i.val, j.val))
  let U : Matrix (Fin n) (Fin r) (MvPolynomial Letters R) :=
    Matrix.of fun i j => X (Sum.inr (i.val, j.val))
  let a : Prod Nat Nat -> R := fun z =>
    if h : z.1 < r then if (u (Fin.mk z.1 h)).val = z.2 then 1 else 0 else 0
  let b : Prod Nat Nat -> R := fun z =>
    if h : z.2 < r then if z.1 = (v (Fin.mk z.2 h)).val then 1 else 0 else 0
  let q := eval (Sum.elim a b)
  have row : L.map q = (1 : Matrix (Fin m) (Fin m) R).submatrix u id := by
    apply Matrix.ext
    intro i j
    simp [L, q, a, Matrix.one_apply, Fin.ext_iff]
  have col : U.map q = (1 : Matrix (Fin n) (Fin n) R).submatrix id v := by
    apply Matrix.ext
    intro i j
    simp [U, q, b, Matrix.one_apply, Fin.ext_iff]
  have mid : (A.map C).map q = A := by
    apply Matrix.ext
    intro i j
    exact eval_C _
  have h : q (minorTest A r) = ((L * A.map C * U).map q).det := q.map_det _
  rw [Matrix.map_mul, Matrix.map_mul, row, col, mid] at h
  have mul : (1 : Matrix (Fin m) (Fin m) R).submatrix u id * A =
      A.submatrix u id := by
    simpa using (Matrix.submatrix_mul (1 : Matrix (Fin m) (Fin m) R) A u id id
      Function.bijective_id).symm
  rw [mul, <- Matrix.submatrix_mul A 1 u id v Function.bijective_id, Matrix.mul_one] at h
  intro zero
  exact nz (h.symm.trans ((congrArg q zero).trans (map_zero q)))

/-- The test at the exact rank is nonzero, including at rank zero. -/
theorem minorTest_rank (A : Matrix (Fin m) (Fin n) K) :
    Not (minorTest A A.rank = 0) := by
  refine (exists_rank_minor A).elim fun u hu => hu.elim fun v hv => ?_
  exact minorTest_of_minor A _ u v hv.2.2

/-- Forming the polynomial and changing coefficients commute. -/
theorem map_minorTest {S : Type*} [CommRing S] (f : RingHom R S)
    (A : Matrix (Fin m) (Fin n) R) (r : Nat) :
    MvPolynomial.map f (minorTest A r) = minorTest (A.map f) r := by
  let L : Matrix (Fin r) (Fin m) (MvPolynomial Letters R) :=
    Matrix.of fun i j => X (Sum.inl (i.val, j.val))
  let U : Matrix (Fin n) (Fin r) (MvPolynomial Letters R) :=
    Matrix.of fun i j => X (Sum.inr (i.val, j.val))
  let q : RingHom (MvPolynomial Letters R) (MvPolynomial Letters S) := MvPolynomial.map f
  have h : q (minorTest A r) = ((L * A.map C * U).map q).det := q.map_det _
  rw [Matrix.map_mul, Matrix.map_mul] at h
  refine h.trans (congrArg Matrix.det ?_)
  have row : L.map q = (Matrix.of fun (i : Fin r) (j : Fin m) =>
      X (Sum.inl (i.val, j.val)) : Matrix (Fin r) (Fin m) (MvPolynomial Letters S)) := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.map_X _ _
  have col : U.map q = (Matrix.of fun (i : Fin n) (j : Fin r) =>
      X (Sum.inr (i.val, j.val)) : Matrix (Fin n) (Fin r) (MvPolynomial Letters S)) := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.map_X _ _
  have mid : (A.map C).map q = (A.map f).map C := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.map_C _ _
  rw [row, col, mid]

variable {I T : Type*} [Fintype I] [Fintype T] {a b c : I -> Nat}

/-- A list of allowed rank profiles gives a single polynomial.
Each test uses a matrix and a presentation of its kernel. -/
def rankSelector (A : forall i, Matrix (Fin (a i)) (Fin (b i)) R)
    (B : forall i, Matrix (Fin (b i)) (Fin (c i)) R) (r : T -> I -> Nat) :
    MvPolynomial T (MvPolynomial Letters R) :=
  Finset.univ.sum fun z => X z * C (Finset.univ.prod fun i =>
    minorTest (A i) (r z i) * minorTest (B i) (b i - r z i))

/-- The very same expression can be used before reduction at
every place. -/
theorem map_rankSelector {S : Type*} [CommRing S] (f : RingHom R S)
    (A : forall i, Matrix (Fin (a i)) (Fin (b i)) R)
    (B : forall i, Matrix (Fin (b i)) (Fin (c i)) R) (r : T -> I -> Nat) :
    MvPolynomial.map (MvPolynomial.map f) (rankSelector A B r) =
      rankSelector (fun i => (A i).map f) (fun i => (B i).map f) r := by
  simp only [rankSelector, map_sum, _root_.map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, map_prod, map_minorTest]

/-- On an exact family, nonvanishing as a formal polynomial is
equivalent to simultaneous membership in the allowed profiles. -/
theorem rankSelector_ne_zero_iff (A : forall i, Matrix (Fin (a i)) (Fin (b i)) K)
    (B : forall i, Matrix (Fin (b i)) (Fin (c i)) K) (r : T -> I -> Nat)
    (rel : forall i, (B i).mulVecLin.range = (A i).mulVecLin.ker) :
    Not (rankSelector A B r = 0) <-> _root_.Exists fun z => forall i, (A i).rank = r z i := by
  classical
  have total (i : I) : (A i).rank + (B i).rank = b i := by
    change Module.finrank K (A i).mulVecLin.range +
      Module.finrank K (B i).mulVecLin.range = _
    rw [rel]
    simpa using (A i).mulVecLin.finrank_range_add_finrank_ker
  let h : T -> MvPolynomial Letters K := fun z => Finset.univ.prod fun i =>
    minorTest (A i) (r z i) * minorTest (B i) (b i - r z i)
  constructor
  case mp =>
    intro nz
    have someTerm : _root_.Exists fun z => Not (h z = 0) := by
      by_contra none
      apply nz
      apply Finset.sum_eq_zero
      intro z _
      have zero : h z = 0 := not_not.mp (fun nh => none (_root_.Exists.intro z nh))
      change X z * C (h z) = 0
      rw [zero, map_zero, mul_zero]
    refine someTerm.elim fun z hz => _root_.Exists.intro z (fun i => ?_)
    have hi := Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)
    have left := le_rank_of_minorTest (A i) (r z i) (left_ne_zero_of_mul hi)
    have right := le_rank_of_minorTest (B i) (b i - r z i) (right_ne_zero_of_mul hi)
    have eq := total i
    omega
  case mpr =>
    intro existsProfile
    refine existsProfile.elim fun z hz => ?_
    have good : Not (h z = 0) := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have second : b i - r z i = (B i).rank := by
        have eq := total i
        have hzi := hz i
        omega
      rw [second, <- hz]
      exact mul_ne_zero (minorTest_rank _) (minorTest_rank _)
    let pi : T -> MvPolynomial Letters K := fun j => if j = z then 1 else 0
    have pick : eval pi (rankSelector A B r) = h z := by
      change eval pi (Finset.univ.sum fun j => X j * C (h j)) = _
      simp [pi, ite_mul]
    intro zero
    exact good (pick.symm.trans ((congrArg (eval pi) zero).trans (map_zero _)))

section Pencil

variable {J : Type*} [Fintype J] [DecidableEq J] {F : Type*} [Field F]

/-- An affine matrix pencil gives one determinant polynomial over the
base field. Its degree costs only the rank of the moving part. The
identity holds after evaluation in every commutative algebra. -/
theorem exists_det_pencil_of_rank (A B : Matrix J J F) :
    _root_.Exists fun f : Polynomial F => f.natDegree <= B.rank /\
      forall (L : Type*) [CommRing L] [Algebra F L] (x : L),
        Polynomial.aeval x f =
          (A.map (algebraMap F L) + HSMul.hSMul x (B.map (algebraMap F L))).det := by
  let M := fun t : Finset J => Matrix.of (t.piecewise (fun i => B i) (fun i => A i))
  let term := fun t : Finset J =>
    Polynomial.X ^ t.card * Polynomial.C (M t).det
  refine _root_.Exists.intro (Finset.univ.sum term) (And.intro ?_ ?_)
  next =>
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro t _
    by_cases h : (M t).det = 0
    next => simp [h]
    refine le_trans (Polynomial.natDegree_mul_C_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    have same (i : J) (hi : Membership.mem t i) : M t i = B i := by
      change t.piecewise (fun j => B j) (fun j => A j) i = B i
      simp only [Finset.piecewise, ite_eq_left hi]
    have indep : LinearIndependent F (fun i : t => B i.val) := by
      have e : (fun i : t => B i.val) = (fun i : t => M t i.val) :=
        funext fun i => (same i.val i.property).symm
      rw [e]
      exact (linearIndependent_rows_of_det_ne_zero h).comp
        (fun i : t => i.val) Subtype.val_injective
    rw [rank_eq_finrank_span_row, <- Fintype.card_coe, <- finrank_span_eq_card indep]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro v hv
    exact _root_.Exists.elim hv (fun i hi => _root_.Exists.intro i.val hi)
  next =>
    intro L _ _ x
    let a := algebraMap F L
    let D : MultilinearMap L (fun _ : J => J -> L) L :=
      detRowAlternating.toMultilinearMap
    rw [map_sum, add_comm]
    change _ = D ((fun i => HSMul.hSMul x ((B.map a) i)) + (fun i => (A.map a) i))
    rw [D.map_add_univ]
    apply Finset.sum_congr rfl
    intro t _
    let N := fun i => ((M t).map a) i
    have eq : t.piecewise (fun i => HSMul.hSMul x ((B.map a) i)) (fun i => (A.map a) i) =
        t.piecewise (fun i => HSMul.hSMul x (N i)) N := by
      funext i j
      by_cases hi : Membership.mem t i
      next => simp only [N, M, Finset.piecewise, ite_eq_left hi, Pi.smul_apply, map_apply, of_apply]
      next => simp only [N, M, Finset.piecewise, ite_eq_right hi, map_apply, of_apply]
    rw [eq, D.map_piecewise_smul (fun _ => x) N t, smul_eq_mul, Finset.prod_const]
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, RingHom.map_det]
    rfl

/-- A minor of maximal rank at the reference parameter gives a
polynomial of degree at most the rank of the perturbation. It
vanishes everywhere the rank drops below that reference value. -/
theorem exists_rank_drop_polynomial {L : Type*} [Field L] [Algebra F L]
    (A B : Matrix (Fin m) (Fin n) F) (s : L) :
    let P := fun x : L => A.map (algebraMap F L) + HSMul.hSMul x (B.map (algebraMap F L))
    _root_.Exists fun f : Polynomial F => f.natDegree <= B.rank /\
      Not (Polynomial.aeval s f = 0) /\
      forall x, (P x).rank < (P s).rank -> Polynomial.aeval x f = 0 := by
  intro P
  refine (exists_rank_minor (P s)).elim fun u hu => hu.elim fun v hv => ?_
  refine (exists_det_pencil_of_rank (A.submatrix u v) (B.submatrix u v)).elim fun f hf => ?_
  have eval (x : L) : Polynomial.aeval x f = ((P x).submatrix u v).det := hf.2 L x
  refine _root_.Exists.intro f (And.intro (hf.1.trans (rank_submatrix_le B u v))
    (And.intro ?_ ?_))
  next => rw [eval]; exact hv.2.2
  next =>
    intro x hx
    rw [eval]
    by_contra nz
    have h := rank_submatrix_le (P x) u v
    rw [rank_of_det_ne_zero nz, Fintype.card_fin] at h
    exact (not_lt_of_ge h) hx

end Pencil

end Matrix

end
