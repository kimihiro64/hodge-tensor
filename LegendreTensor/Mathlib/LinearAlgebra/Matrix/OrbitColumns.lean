/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A distinguished column and the images of one vector

The columns are one vector and its images under a family of operators.
Passing to a quotient gives a rank test. Over a commutative ring a row
may have different divisors on the original vector and on its images.
The determinant test retains the two divisors in each row.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

variable {R K n m : Type*} [CommRing R] [Field K]

section Divisibility

variable [Fintype n] [DecidableEq n]

/-- A row has divisor b on the distinguished column and d elsewhere.
The product has to allow every possible row for that column. -/
theorem dvd_det_of_column_factors (M : Matrix n n R) (o : n) (b d : n -> R) (z : R)
    (hb : forall i, Dvd.dvd (b i) (M i o))
    (hd : forall i j, Not (j = o) -> Dvd.dvd (d i) (M i j))
    (h : forall i, Dvd.dvd z (b i * (Finset.univ.erase i).prod d)) :
    Dvd.dvd z M.det := by
  rw [<- det_transpose, det_apply']
  apply Finset.dvd_sum
  intro p _
  apply dvd_mul_of_dvd_right
  let k := p.symm o
  have hk : p k = o := p.apply_symm_apply o
  rw [<- Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  apply dvd_trans (h k)
  apply mul_dvd_mul
  next =>
    rw [transpose_apply, hk]
    exact hb k
  next =>
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [transpose_apply]
    exact hd i (p i) (fun e => (Finset.mem_erase.mp hi).1 (p.injective (e.trans hk.symm)))

/-- The divisibility test is best possible from the two lists of row
divisors alone. Each constraint is witnessed by a permuted diagonal. -/
theorem dvd_det_column_factors_iff (o : n) (b d : n -> R) (z : R) :
    (forall M : Matrix n n R, (forall i, Dvd.dvd (b i) (M i o)) ->
      (forall i j, Not (j = o) -> Dvd.dvd (d i) (M i j)) -> Dvd.dvd z M.det) <->
    forall i, Dvd.dvd z (b i * (Finset.univ.erase i).prod d) := by
  constructor
  next =>
    intro h k
    let p := Equiv.swap o k
    let v := fun i => if i = k then b i else d i
    let M := (diagonal v).submatrix id p
    have hp : p o = k := Equiv.swap_apply_left o k
    have hm : Dvd.dvd z M.det := by
      apply h
      next =>
        intro i
        unfold M
        by_cases hi : i = k
        next =>
          rw [hi, submatrix_apply, id_eq, hp, diagonal_apply_eq,
            show v k = b k from ite_eq_left rfl]
        next => rw [submatrix_apply, id_eq, hp, diagonal_apply_ne _ hi]; exact dvd_zero _
      next =>
        intro i j hj
        unfold M
        by_cases hi : i = p j
        next =>
          have ne : Not (p j = k) := fun e => hj (p.injective (e.trans hp.symm))
          rw [hi, submatrix_apply, id_eq, diagonal_apply_eq,
            show v (p j) = d (p j) from ite_eq_right ne]
        next => rw [submatrix_apply, id_eq, diagonal_apply_ne _ hi]; exact dvd_zero _
    have hd : Dvd.dvd z (M.submatrix id p.symm).det := by
      rw [det_permute']
      exact dvd_mul_of_dvd_right hm _
    have he : M.submatrix id p.symm = diagonal v := by
      ext i j
      simp only [M, submatrix_apply, id_eq, Equiv.apply_symm_apply]
    rw [he, det_diagonal, <- Finset.mul_prod_erase _ _ (Finset.mem_univ k)] at hd
    have eq : (Finset.univ.erase k).prod v = (Finset.univ.erase k).prod d := by
      apply Finset.prod_congr rfl
      intro i hi
      exact ite_eq_right (Finset.mem_erase.mp hi).1
    rw [eq, show v k = b k from ite_eq_left rfl] at hd
    exact hd
  next => exact fun h M hb hd => dvd_det_of_column_factors M o b d z hb hd h

end Divisibility

variable [Fintype n]

/-- The original vector at none and one image per remaining column. -/
def orbitColumns (A : n -> Matrix (Option n) (Option n) R) (s : Option n -> R) :
    Matrix (Option n) (Option n) R :=
  Matrix.of fun i j => Option.elim j (s i) (fun k => (A k).mulVec s i)

/-- Row evaluation retains the same vector in every column. -/
theorem mul_orbitColumns (A : n -> Matrix (Option n) (Option n) R) (s : Option n -> R)
    (B : Matrix m (Option n) R) (i : m) (j : Option n) :
    (B * orbitColumns A s) i j =
      Option.elim j (B.mulVec s i) (fun k => B.mulVec ((A k).mulVec s) i) := by
  cases j <;> rfl

/-- The sharp row test after an arbitrary integral change of rows.
The determinant of that change is retained in the conclusion. -/
theorem dvd_det_orbitColumns [DecidableEq n]
    (A : n -> Matrix (Option n) (Option n) R) (s : Option n -> R)
    (B : Matrix (Option n) (Option n) R) (b d : Option n -> R) (z : R)
    (hb : forall i, Dvd.dvd (b i) (B.mulVec s i))
    (hd : forall i k, Dvd.dvd (d i) (B.mulVec ((A k).mulVec s) i))
    (h : forall i, Dvd.dvd z (b i * (Finset.univ.erase i).prod d)) :
    Dvd.dvd z (B.det * (orbitColumns A s).det) := by
  rw [<- det_mul]
  refine dvd_det_of_column_factors _ none b d z ?_ ?_ h
  next =>
    intro i
    rw [mul_orbitColumns]
    exact hb i
  next =>
    intro i j hj
    rw [mul_orbitColumns]
    cases j with
    | none => exact False.elim (hj rfl)
    | some k => exact hd i k

/-- Rank lost in a simultaneous projection is lost from the original
matrix. All operations are over the same field. -/
theorem rank_orbitColumns_le
    (A : n -> Matrix (Option n) (Option n) K) (s : Option n -> K)
    (B : Matrix m (Option n) K) (hs : forall k, B.mulVec ((A k).mulVec s) = 0) :
    B.rank + (orbitColumns A s).rank <= 1 + Fintype.card (Option n) := by
  let e : Option n -> K := fun j => Option.elim j 1 (fun _ => 0)
  have he : B * orbitColumns A s = vecMulVec (B.mulVec s) e := by
    ext i j
    rw [mul_orbitColumns, vecMulVec_apply]
    cases j with
    | none => exact (mul_one _).symm
    | some k =>
      change B.mulVec ((A k).mulVec s) i = _ * 0
      rw [hs, mul_zero]
      rfl
  have ht := rank_mul_ge B (orbitColumns A s)
  rw [he] at ht
  exact ht.trans (Nat.add_le_add_right (rank_vecMulVec_le _ _) _)

/-- Two independent rows annihilating every image rule out a cyclic
vector in one step. Only the values at the selected vector are used. -/
theorem det_orbitColumns_eq_zero [DecidableEq n]
    (A : n -> Matrix (Option n) (Option n) K) (s : Option n -> K)
    (B : Matrix m (Option n) K) (hs : forall k, B.mulVec ((A k).mulVec s) = 0)
    (hr : 1 < B.rank) : (orbitColumns A s).det = 0 := by
  by_contra h
  have r := rank_orbitColumns_le A s B hs
  rw [rank_of_det_ne_zero h] at r
  exact (not_le_of_gt hr) (Nat.le_of_add_le_add_right r)

/-- If the same test also kills the original vector, one nonzero
row suffices. This includes an empty list of operators. -/
theorem det_orbitColumns_eq_zero_of_ker [DecidableEq n]
    (A : n -> Matrix (Option n) (Option n) K) (s : Option n -> K)
    (B : Matrix m (Option n) K) (hs : forall k, B.mulVec ((A k).mulVec s) = 0)
    (h0 : B.mulVec s = 0) (hr : 0 < B.rank) : (orbitColumns A s).det = 0 := by
  by_contra h
  have he : B * orbitColumns A s = 0 := by
    ext i j
    rw [mul_orbitColumns]
    cases j with
    | none => rw [h0]; rfl
    | some k =>
      change B.mulVec ((A k).mulVec s) i = 0
      rw [hs]
      rfl
  have e := rank_mul_eq_left_of_det_ne_zero (orbitColumns A s) B h
  rw [he, rank_zero] at e
  exact (ne_of_gt hr) e.symm

section Polynomial

variable {l i j : Type*} [Fintype l] [DecidableEq n]

/-- The same indeterminates in every column, with their allowed linear
combinations given by the columns of P. -/
def orbitPolynomial (A : n -> Matrix (Option n) (Option n) R)
    (P : Matrix (Option n) l R) : MvPolynomial l R :=
  (orbitColumns (fun k => (A k).map MvPolynomial.C)
    ((P.map MvPolynomial.C).mulVec MvPolynomial.X)).det

/-- Specialization computes the determinant on a single vector. -/
theorem eval_orbitPolynomial (A : n -> Matrix (Option n) (Option n) R)
    (P : Matrix (Option n) l R) (x : l -> R) :
    MvPolynomial.eval x (orbitPolynomial A P) = (orbitColumns A (P.mulVec x)).det := by
  let f : RingHom (MvPolynomial l R) R := MvPolynomial.eval x
  have e (B : Matrix (Option n) l R) :
      Function.comp f ((B.map MvPolynomial.C).mulVec MvPolynomial.X) = B.mulVec x := by
    funext a
    rw [Function.comp_apply, RingHom.map_mulVec]
    have h : (B.map MvPolynomial.C).map f = B := by
      ext u v
      exact MvPolynomial.eval_C _
    rw [h, show Function.comp f MvPolynomial.X = x from
      funext (fun k => MvPolynomial.eval_X k)]
  unfold orbitPolynomial
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext a b
  cases b with
  | none => exact congrFun (e P) a
  | some k =>
    change f (((A k).map MvPolynomial.C).mulVec
      ((P.map MvPolynomial.C).mulVec MvPolynomial.X) a) = (A k).mulVec (P.mulVec x) a
    rw [RingHom.map_mulVec, e]
    have h : ((A k).map MvPolynomial.C).map f = A k := by
      ext u v
      exact MvPolynomial.eval_C _
    rw [h]

/-- Given linear parametrizations of the simultaneous kernel and
eigenvector conditions, one polynomial per subspace gives an exact
existence test over an infinite field. The operators need not commute. -/
theorem exists_orbitColumns_iff [Infinite K]
    (A : n -> Matrix (Option n) (Option n) K) (G : Matrix m (Option n) K)
    (C : i -> Matrix (Option n) (Option n) K) (P : j -> Matrix (Option n) l K)
    (cover : forall s : Option n -> K,
      (G.mulVec s = 0 /\ forall a, exists c : K, (C a).mulVec s = HSMul.hSMul c s) <->
      exists t x, (P t).mulVec x = s) :
    (exists s : Option n -> K, G.mulVec s = 0 /\
      (forall a, exists c : K, (C a).mulVec s = HSMul.hSMul c s) /\
      Not ((orbitColumns A s).det = 0)) <->
    exists t, Not (orbitPolynomial A (P t) = 0) := by
  constructor
  next =>
    intro h
    refine h.elim fun s hs => ?_
    have hp := (cover s).mp (And.intro hs.1 hs.2.1)
    refine hp.elim fun t ht => ht.elim fun x hx => Exists.intro t ?_
    intro hz
    have hv := eval_orbitPolynomial A (P t) x
    rw [hz, map_zero, hx] at hv
    exact hs.2.2 hv.symm
  next =>
    intro h
    refine h.elim fun t ht => ?_
    by_contra hn
    apply ht
    apply MvPolynomial.funext
    intro x
    have hp := (cover ((P t).mulVec x)).mpr (Exists.intro t (Exists.intro x rfl))
    rw [eval_orbitPolynomial, map_zero]
    by_contra hdet
    exact hn (Exists.intro _ (And.intro hp.1 (And.intro hp.2 hdet)))

end Polynomial

end Matrix

end
