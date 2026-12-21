/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FrobeniusRank
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankDivisor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Rank bounds under simultaneous real and modular errors

The determinant argument of OpenAI, Arithmetic tensor geometry (11 December
2026), Theorem 2.1, applied to the identity block. The joint charge for a
rank-sized minor and the omitted dimensions gives a stronger coefficient.
The estimates here also allow integral bases other than two.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {base b q R : Nat} {e : Real}

private theorem price_nonneg (hp : 2 <= base) (hq : 1 <= q) :
    0 <= (q : Real) * Real.log base - Real.log 2 := by
  have p : (2 : Real) <= base := by exact_mod_cast hp
  have s : (1 : Real) <= q := by exact_mod_cast hq
  have pos := Real.log_pos (show (1 : Real) < base by linarith)
  have l : Real.log 2 <= Real.log base := Real.log_le_log (by norm_num) p
  linarith only [l, mul_le_mul_of_nonneg_right s pos.le]

/-- Exact powers before taking logarithms. All charges concern a single
nonzero minor and its complementary dimension. -/
theorem two_error_rank_pow (Z G : Matrix n n Real) (hp : 0 < base)
    (den : forall i j, _root_.Exists fun c : Int => (base : Real)^b * Z i j = c)
    (high : forall i j, _root_.Exists fun c : Int => G i j = (base : Real)^q * c)
    (hr : Z.rank <= R) (he : 0 <= e)
    (err : (1 - (Z + G)).frobeniusSq <= e^2 * Fintype.card n) :
    And ((1-e^2) * Fintype.card n <= ((Z + G).rank : Real))
      ((base : Real) ^ (q * (Z + G).rank) * 2^(Fintype.card n - (Z + G).rank) <=
        (base : Real) ^ ((b+q)*R) * (1+e)^Fintype.card n) := by
  have est := (Z+G).exists_padded_minor he err
  let u := est.2.choose
  let v := est.2.choose_spec.choose
  have both := est.2.choose_spec.choose_spec
  have arith := pow_le_abs_det_submatrix Z G hp den high hr u v both.1
  rw [Fintype.card_fin] at arith
  refine And.intro est.1 ?_
  refine le_trans (mul_le_mul_of_nonneg_right arith (pow_pos (by norm_num : (0:Real) < 2)
    (Fintype.card n - (Z+G).rank)).le) ?_
  rw [mul_assoc, mul_comm (abs _)]
  exact mul_le_mul_of_nonneg_left both.2 (pow_pos (Nat.cast_pos.mpr hp) _).le

/-- A uniform rank estimate in natural logarithms. The coefficient is
positive for every error strictly less than one and every q at least one. -/
theorem two_error_rank_log (Z G : Matrix n n Real) (hp : 2 <= base) (hq : 1 <= q)
    (den : forall i j, _root_.Exists fun c : Int => (base : Real)^b * Z i j = c)
    (high : forall i j, _root_.Exists fun c : Int => G i j = (base : Real)^q * c)
    (hr : Z.rank <= R) (he : 0 <= e)
    (err : (1 - (Z + G)).frobeniusSq <= e^2 * Fintype.card n) :
    (Fintype.card n : Real) *
        ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e)) <=
      (b + (q : Real)) * R * Real.log base := by
  have hp' : 0 < base := by omega
  have p : 0 < (base : Real) := Nat.cast_pos.mpr hp'
  have two : (0 : Real) < 2 := by norm_num
  have one : 0 < 1+e := by linarith
  have ar := two_error_rank_pow Z G hp' den high hr he err
  have lw := Real.log_le_log (mul_pos (pow_pos p _) (pow_pos two _)) ar.2
  rw [Real.log_mul (pow_pos p _).ne' (pow_pos two _).ne',
    Real.log_mul (pow_pos p _).ne' (pow_pos one _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Nat.cast_sub (Z+G).rank_le_card_width,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_add] at lw
  linarith only [lw, mul_le_mul_of_nonneg_left ar.1 (price_nonneg hp hq)]

/-- Strict positivity for every nontrivial integral base in the full
small-error range. -/
theorem two_error_log_coefficient_pos (hp : 2 <= base) (hq : 1 <= q)
    (he : 0 <= e) (hlt : e < 1) :
    0 < (q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e) := by
  have h : Real.log (1+e) < Real.log 2 :=
    Real.log_lt_log (by linarith) (by linarith)
  have sq : 0 <= 1-e^2 := by nlinarith
  linarith only [h, mul_nonneg (price_nonneg hp hq) sq]

section Blocks

variable {m p t : Type*} [Fintype m] [Fintype p] [Fintype t] [Nonempty t]

/-- Entry addresses for a family of equal-sized blocks. Individual rows or
columns may recur in different blocks, but entries must be disjoint. -/
def blockAddress (u : t -> n -> m) (v : t -> n -> p) (a : Prod t (Prod n n)) : Prod m p :=
  (u a.1 a.2.1, v a.1 a.2.2)

omit [DecidableEq n] [Nonempty t] in
private theorem block_energy (A : Matrix m p Real)
    (u : t -> n -> m) (v : t -> n -> p)
    (hinj : Function.Injective (blockAddress u v)) :
    (Finset.univ.sum fun a => (A.submatrix (u a) (v a)).frobeniusSq) <=
      A.frobeniusSq := by
  classical
  let f (x : Prod m p) := A x.1 x.2 ^ 2
  have h : (Finset.univ.sum fun x => f (blockAddress u v x)) <= Finset.univ.sum f := by
    rw [<- Finset.sum_image hinj.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  simpa only [Fintype.sum_prod_type, f, blockAddress, submatrix_apply, frobeniusSq] using h

omit [Nonempty t] in
/-- The target is the union of disjoint unit blocks with zeros elsewhere. -/
theorem frobeniusSq_of_identity_blocks (Y : Matrix m p Real)
    (u : t -> n -> m) (v : t -> n -> p)
    (hinj : Function.Injective (blockAddress u v))
    (hblock : forall a, Y.submatrix (u a) (v a) = 1)
    (hoff : forall x : Prod m p, Not (Set.range (blockAddress u v) x) -> Y x.1 x.2 = 0) :
    Y.frobeniusSq = (Fintype.card t : Real) * Fintype.card n := by
  have h := Fintype.sum_of_injective (blockAddress u v) hinj
    (fun a => ((1 : Matrix n n Real) a.2.1 a.2.2)^2)
    (fun x => Y x.1 x.2 ^ 2)
    (fun x hx => by rw [hoff x hx]; norm_num)
    (fun a => by rw [<- hblock a.1]; rfl)
  simp only [Fintype.sum_prod_type] at h
  simpa [one_apply, frobeniusSq] using h.symm

omit [Fintype t] in
/-- Select a common block from the original global error budget. -/
theorem exists_small_identity_block [Finite t] (Y A : Matrix m p Real)
    (u : t -> n -> m) (v : t -> n -> p)
    (hinj : Function.Injective (blockAddress u v))
    (hblock : forall a, Y.submatrix (u a) (v a) = 1)
    (hoff : forall x : Prod m p, Not (Set.range (blockAddress u v) x) -> Y x.1 x.2 = 0)
    (err : (Y - A).frobeniusSq <= e^2 * Y.frobeniusSq) :
    _root_.Exists fun a => (1 - A.submatrix (u a) (v a)).frobeniusSq <=
      e^2 * Fintype.card n := by
  let : Fintype t := Fintype.ofFinite t
  have h := le_trans (block_energy (Y - A) u v hinj) err
  rw [Y.frobeniusSq_of_identity_blocks u v hinj hblock hoff] at h
  by_contra! bad
  have lt : (Finset.univ.sum fun _ : t => e^2 * Fintype.card n) <
      (Finset.univ.sum fun a => ((Y - A).submatrix (u a) (v a)).frobeniusSq) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
    change _ < (Y.submatrix (u a) (v a) - A.submatrix (u a) (v a)).frobeniusSq
    rw [hblock]
    exact bad a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lt
  linarith only [lt, h]

omit [Fintype t] in
/-- Robust cut rank for every flattening with the displayed disjoint
identity blocks. The two modular assumptions are entrywise. -/
theorem two_error_rank_blocks [Finite t] (Y Z G : Matrix m p Real)
    (u : t -> n -> m) (v : t -> n -> p)
    (hinj : Function.Injective (blockAddress u v))
    (hblock : forall a, Y.submatrix (u a) (v a) = 1)
    (hoff : forall x : Prod m p, Not (Set.range (blockAddress u v) x) -> Y x.1 x.2 = 0)
    (hp : 2 <= base) (hq : 1 <= q)
    (den : forall i j, _root_.Exists fun c : Int => (base : Real)^b * Z i j = c)
    (high : forall i j, _root_.Exists fun c : Int => G i j = (base : Real)^q * c)
    (he : 0 <= e) (err : (Y - (Z+G)).frobeniusSq <= e^2 * Y.frobeniusSq) :
    (Fintype.card n : Real) *
        ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e)) <=
      (b + (q : Real)) * Z.rank * Real.log base := by
  have witness := Y.exists_small_identity_block (Z+G) u v hinj hblock hoff err
  let a := witness.choose
  exact two_error_rank_log (Z.submatrix (u a) (v a)) (G.submatrix (u a) (v a))
    hp hq (fun i j => den _ _) (fun i j => high _ _) (Z.rank_submatrix_le _ _)
    he witness.choose_spec

end Blocks

/-- In the dyadic case, the new numerator strictly dominates the
one in Theorem 2.1 for every strictly positive error below one.
Both numerators are written in natural logarithms. -/
theorem dyadic_rank_coefficient_lt (q : Nat) (he : 0 < e) (hlt : e < 1) :
    (1-e^2) * (q * Real.log 2 - Real.log (1+e / Real.sqrt (1-e^2))) <
      (q * Real.log 2 - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e) := by
  have sq : 0 < 1-e^2 := by nlinarith
  have r : 0 < Real.sqrt (1-e^2) := Real.sqrt_pos.mpr sq
  have t : Real.sqrt (1-e^2) <= 1 := by
    nlinarith [Real.sq_sqrt sq.le]
  have p : e <= e / Real.sqrt (1-e^2) := by
    simpa using div_le_div_of_nonneg_left he.le r t
  have l : Real.log (1+e) <= Real.log (1+e / Real.sqrt (1-e^2)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h : Real.log (1+e) < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left l sq.le,
    mul_pos (pow_pos he 2) (sub_pos.mpr h)]

end Matrix

end
