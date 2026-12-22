/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# A small separated approximation to the equality table

The finite packing argument uses sixteen symbols. Each label gets a
word of length t, and different labels agree on fewer than half the
positions. Counting agreements costs sixteen columns per position.
-/

set_option autoImplicit false

namespace Matrix
noncomputable section

private abbrev Letters (t : Nat) := Fin t -> Fin 16

private def agreement {t : Nat} (x y : Letters t) : Nat :=
  (Finset.univ.filter fun i => x i = y i).card

private def near {t : Nat} (x : Letters t) : Finset (Letters t) :=
  Finset.univ.filter fun y => t <= 2 * agreement x y

private theorem near_bound {t : Nat} (x : Letters t) : (near x).card <= 8^t := by
  classical
  let diff (y : Letters t) := Finset.univ.filter fun i => Not (x i = y i)
  let fiber (S : Finset (Fin t)) := (near x).filter fun y => diff y = S
  have bound (S : Finset (Fin t)) : (fiber S).card <= 4^t := by
    by_cases hit : (fiber S).Nonempty
    next =>
      refine Exists.elim hit (fun y hy => ?_)
      have mem := Finset.mem_filter.mp hy
      have high := (Finset.mem_filter.mp mem.1).2
      have split : agreement x y + (diff y).card = t := by
        unfold agreement diff
        rw [Finset.card_filter_add_card_filter_not,
          Finset.card_univ, Fintype.card_fin]
      have small : 2*S.card <= t := by rw [<- mem.2]; omega
      let f (y : fiber S) (i : S) := y.val i.val
      have inj : Function.Injective f := by
        intro u v h
        apply Subtype.ext
        funext i
        by_cases hi : Membership.mem S i
        next => exact congrFun h (Subtype.mk i hi)
        have fixed (z : fiber S) : x i = z.val i := by
          by_contra bad
          apply hi
          rw [<- (Finset.mem_filter.mp z.property).2]
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) bad)
        exact (fixed u).symm.trans (fixed v)
      have lo := Fintype.card_le_of_injective f inj
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at lo
      have cost := Nat.pow_le_pow_right (by decide : 0 < 4) small
      rw [pow_mul] at cost
      exact lo.trans cost
    next =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hit, Finset.card_empty]
      exact Nat.zero_le _
  have cover : near x <= Finset.univ.biUnion fiber := by
    intro y hy
    exact Finset.mem_biUnion.mpr (Exists.intro (diff y)
      (And.intro (Finset.mem_univ _) (Finset.mem_filter.mpr (And.intro hy rfl))))
  have h := (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ => bound S))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    smul_eq_mul, <- mul_pow] at h
  exact h

private theorem pack_letters (t n : Nat) (hn : n <= 2^t) :
    Exists fun w : Fin n -> Letters t =>
      forall i j, Not (i = j) -> 2 * agreement (w i) (w j) < t := by
  classical
  induction n with
  | zero => exact Exists.intro (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ n ih =>
    refine Exists.elim (ih (Nat.le_of_succ_le hn)) (fun w hw => ?_)
    let U := Finset.univ.biUnion (fun i => near (w i))
    have bound : U.card <= n * 8^t := by
      have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun i => near (w i))
      have b := h.trans (Finset.sum_le_sum fun i _ => near_bound (w i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at b
      exact b
    have free : Exists fun y : Letters t => Not (Membership.mem U y) := by
      by_contra! all
      have eq : U = Finset.univ := Finset.eq_univ_of_forall all
      rw [eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at bound
      have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le hn)
        (by exact Nat.pow_pos (by decide) : 0 < 8^t)
      rw [<- mul_pow] at lt
      exact (not_lt_of_ge bound) lt
    refine Exists.elim free (fun y hy => ?_)
    have far (i : Fin n) : 2 * agreement (w i) y < t := by
      by_contra! bad
      exact hy (Finset.mem_biUnion.mpr (Exists.intro i
        (And.intro (Finset.mem_univ _) (Finset.mem_filter.mpr
          (And.intro (Finset.mem_univ _) bad)))))
    refine Exists.intro (Fin.cons y w) ?_
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    next => exact fun ne => False.elim (ne rfl)
    next j =>
      intro _
      simp only [Fin.cons_zero, Fin.cons_succ]
      simpa only [agreement, eq_comm] using far j
    next i =>
      intro _
      simpa only [Fin.cons_succ, Fin.cons_zero] using far i
    next i j =>
      intro ne
      simpa only [Fin.cons_succ] using hw i j (fun e => ne (congrArg Fin.succ e))

/-- A finite alphabet giving a constant gap on exponentially many labels. -/
theorem exists_agreement_code (t : Nat) :
    Exists fun w : Fin (2^t) -> Fin t -> Fin 16 =>
      forall i j, Not (i = j) ->
        2 * (Finset.univ.filter fun k => w i k = w j k).card < t :=
  pack_letters t (2^t) le_rfl

variable {t : Nat} (w : Fin (2 ^ t) -> Fin t -> Fin 16)

/-- Exactly sixteen separated scalar products per position suffice
for the agreement matrix over a field, with division as in the field. -/
theorem agreement_factor (K : Type*) [Field K] :
    Exists fun U : Matrix (Fin (2^t)) (Prod (Fin t) (Fin 16)) K =>
    Exists fun V : Matrix (Prod (Fin t) (Fin 16)) (Fin (2^t)) K =>
      forall i j, (U * V) i j =
        ((Finset.univ.filter fun k => w i k = w j k).card : K) / (t:K) := by
  let U : Matrix (Fin (2^t)) (Prod (Fin t) (Fin 16)) K :=
    Matrix.of fun i z => if z.2 = w i z.1 then Inv.inv (t:K) else 0
  let V : Matrix (Prod (Fin t) (Fin 16)) (Fin (2^t)) K :=
    Matrix.of fun z j => if z.2 = w j z.1 then 1 else 0
  refine Exists.intro U (Exists.intro V ?_)
  intro i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have step (k : Fin t) : (Finset.univ.sum fun a : Fin 16 =>
      U i (k,a) * V (k,a) j) = if w i k = w j k then Inv.inv (t:K) else 0 := by
    simp [U, V, eq_comm]
  simp_rw [step]
  rw [<- Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The same score counts the rank of a diagonal block, with a
one-bit test per position. -/
theorem agreement_rank (i j : Fin (2 ^ t)) :
    (Matrix.diagonal (fun k => if w i k = w j k then (1:Rat) else 0)).rank =
      (Finset.univ.filter fun k => w i k = w j k).card := by
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  simp

/-- At twice the word length, the sum of all false scores to that
power is at most the reciprocal of the label count. -/
theorem agreement_amplified (pos : 0 < t)
    (dist : forall i j, Not (i = j) ->
      2 * (Finset.univ.filter fun k => w i k = w j k).card < t) (i : Fin (2^t)) :
    (Finset.univ.erase i).sum (fun j =>
      (((Finset.univ.filter fun k => w i k = w j k).card : Rat) / (t:Rat))^(2*t))
        <= (1/2:Rat)^t := by
  let S := Finset.univ.erase i
  have tp : (0:Rat) < (t:Rat) := by exact_mod_cast pos
  have one (j : Fin (2^t)) (hj : Membership.mem S j) :
      (((Finset.univ.filter fun k => w i k = w j k).card : Rat) / (t:Rat))^(2*t)
        <= (1/2:Rat)^(2*t) := by
    gcongr ?_ ^ _
    have h := dist i j (Ne.symm (Finset.mem_erase.mp hj).1)
    apply le_of_lt
    rw [Rat.div_lt_iff tp, div_mul_eq_mul_div, one_mul,
      Rat.lt_div_iff (by norm_num : (0:Rat) < 2), mul_comm]
    exact_mod_cast h
  have h := Finset.sum_le_sum one
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine h.trans ?_
  have size : S.card <= 2^t := by
    simpa only [Fintype.card_fin] using S.card_le_univ
  have den : (0:Rat) <= (1/2:Rat)^(2*t) := pow_nonneg (by norm_num) _
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) den).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, two_mul, pow_add, <- mul_assoc, <- mul_pow]
  rw [show (2:Rat) * (1/2) = 1 by norm_num, one_pow, one_mul]

set_option maxHeartbeats 1400000 in
-- Diagonal dominance transfers rational sums to complex norms and compares both casts.
set_option maxRecDepth 3600 in
/-- The amplified scalar table has full rank again. This is a statement
about the table across all pairs of labels. -/
theorem agreement_power_rank (pos : 0 < t)
    (dist : forall i j, Not (i = j) ->
      2 * (Finset.univ.filter fun k => w i k = w j k).card < t) :
    (Matrix.of fun i j : Fin (2^t) =>
      (((((Finset.univ.filter fun k => w i k = w j k).card : Rat) /
        (t:Rat))^(2*t) : Rat):Complex)).rank = 2^t := by
  let a (i j : Fin (2^t)) :=
    ((Finset.univ.filter fun k => w i k = w j k).card : Rat) / (t:Rat)
  let M : Matrix (Fin (2^t)) (Fin (2^t)) Complex :=
    Matrix.of fun i j => ((a i j ^ (2*t):Rat):Complex)
  change M.rank = 2^t
  have h : IsUnit M := by
    apply (Matrix.isUnit_iff_isUnit_det M).mpr
    apply isUnit_iff_ne_zero.mpr
    apply det_ne_zero_of_sum_row_lt_diag (A := M)
    intro i
    have entry (j : Fin (2^t)) :
        Norm.norm (M i j) = ((a i j ^ (2*t):Rat):Real) := by
      rw [show M i j = ((a i j ^ (2*t):Rat):Complex) from rfl, Complex.norm_ratCast,
        abs_of_nonneg]
      exact Rat.cast_nonneg.mpr (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    have equal : a i i = 1 := by simp [a, pos.ne']
    simp_rw [entry, equal, one_pow, Rat.cast_one]
    rw [<- Rat.cast_sum]
    have small : (1/2:Rat)^t < 1 := by
      rw [div_pow, one_pow, Rat.div_lt_iff (by positivity), one_mul]
      have big : 1 < 2^t := by
        simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) pos
      exact_mod_cast big
    have total := lt_of_le_of_lt (agreement_amplified w pos dist i) small
    exact_mod_cast total
  rw [Matrix.rank_of_isUnit M h, Fintype.card_fin]

theorem agreement_width_lt (ht : 7 <= t) : t * 16 < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    omega

end
end Matrix
