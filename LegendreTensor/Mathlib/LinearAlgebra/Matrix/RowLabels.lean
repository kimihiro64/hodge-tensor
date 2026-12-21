/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FrobeniusRank

/-!
# Error from repeated rows with arbitrary divisible corrections
-/

set_option autoImplicit false

namespace Matrix
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

private theorem int_step (M : Nat) (hm : 2 <= M) (a : Int) :
    1 <= (1 - (M:Real) * a)^2 := by
  rcases le_or_gt a 0 with neg | pos
  next =>
    have le : (M:Real) * a <= 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (by exact_mod_cast neg)
    nlinarith only [le, sq_nonneg ((M:Real) * a)]
  next =>
    have ma : (2:Real) <= M := by exact_mod_cast hm
    have aa : (1:Real) <= a := by exact_mod_cast (show (1:Int) <= a by omega)
    have ge := ma.trans (le_mul_of_one_le_right (Nat.cast_nonneg M) aa)
    nlinarith only [ge, sq_nonneg ((M:Real) * a - 2)]

omit [Fintype I] [DecidableEq I] in
private theorem star_bound (s : Finset I) (j : I) (hj : Membership.mem s j)
    (f : I -> Real) (gap : forall i, Membership.mem s i -> Not (i = j) -> 1 <= (f j - f i)^2) :
    (s.card:Real) - 1 <= s.card * (s.sum fun i => (f i)^2) := by
  classical
  let t := s.erase j
  let n := (t.card:Real)
  have hn : 0 <= n := Nat.cast_nonneg _
  have sz : n + 1 = (s.card:Real) := by
    unfold n
    exact_mod_cast (show t.card + 1 = s.card from Finset.card_erase_add_one hj)
  rcases hn.eq_or_lt with zero | pos
  next =>
    rw [<- sz, <- zero, zero_add, sub_self, one_mul]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have le (i : I) (hi : Membership.mem t i) :
      n <= (n + 1) * (n * (f i)^2 + (f j)^2) := by
    have mem := Finset.mem_erase.mp hi
    have low := mul_le_mul_of_nonneg_left (gap i mem.2 mem.1) hn
    nlinarith only [low, sq_nonneg (n * f i + f j)]
  have bound := Finset.sum_le_sum le
  rw [Finset.sum_const, nsmul_eq_mul, <- Finset.mul_sum, Finset.sum_add_distrib,
    <- Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at bound
  have eq : (t.sum fun i => (f i)^2) + (f j)^2 = s.sum fun i => (f i)^2 :=
    Finset.sum_erase_add s (fun i => (f i)^2) hj
  rw [<- sz, <- eq]
  apply le_of_mul_le_mul_left _ pos
  change n * n <= (n+1) * (n * (t.sum fun i => (f i)^2) + n * (f j)^2) at bound
  linarith only [bound]

omit [DecidableEq I] in
private theorem fiber_energy (E : Matrix I I Real) (s : Finset I)
    (gap : forall j, Membership.mem s j -> forall i, Membership.mem s i ->
      Not (i = j) -> 1 <= (E j j - E i j)^2) :
    (s.card:Real) <= (s.sum fun j => Finset.univ.sum fun i => (E i j)^2) + 1 := by
  by_cases empty : s = (EmptyCollection.emptyCollection : Finset I)
  next => rw [empty]; simp
  have pos : (0:Real) < s.card := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty))
  have h (j : I) (hj : Membership.mem s j) :
      (s.card:Real) - 1 <= s.card * (Finset.univ.sum fun i => (E i j)^2) :=
    (star_bound s j hj (fun i => E i j) (gap j hj)).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (E i j))) pos.le)
  have bound := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, <- Finset.mul_sum] at bound
  exact sub_le_iff_le_add.mp (le_of_mul_le_mul_left bound pos)

/-- If the principal matrix has only J row labels, arbitrary integral
multiples of M cannot reduce its squared error from the identity below
the number of rows minus the number of labels. -/
theorem card_le_frobeniusSq_add_labels (A G : Matrix I I Real) (label : I -> J)
    (same : forall i j, label i = label j -> forall k, A i k = A j k)
    (M : Nat) (hm : 2 <= M)
    (high : forall i j, _root_.Exists fun a : Int => G i j = (M:Real) * a) :
    (Fintype.card I:Real) <= (1 - (A + G)).frobeniusSq + Fintype.card J := by
  classical
  let E := (1 : Matrix I I Real) - (A + G)
  let t (z : J) := Finset.univ.filter (fun i => label i = z)
  have h (z : J) :
      ((t z).sum fun _ => (1:Real)) <=
        ((t z).sum fun j => Finset.univ.sum fun i => (E i j)^2) + 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    apply fiber_energy E
    intro j hj i hi ne
    have l := (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm
    refine _root_.Exists.elim (high j j) (fun a ha => ?_)
    refine _root_.Exists.elim (high i j) (fun b hb => ?_)
    have eq : E j j - E i j = 1 - (M:Real) * ((a - b : Int):Real) := by
      simp only [E, sub_apply, add_apply, one_apply, ite_eq_right ne, ite_true,
        same j i l j, ha, hb, Int.cast_sub]
      ring
    rw [eq]
    exact int_step M hm (a-b)
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)
  unfold t at bound
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise Finset.univ label (fun _ => (1:Real)),
    Finset.sum_fiberwise Finset.univ label
      (fun j => Finset.univ.sum fun i => (E i j)^2)] at bound
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at bound
  rw [Finset.sum_comm] at bound
  exact bound

end
end Matrix
