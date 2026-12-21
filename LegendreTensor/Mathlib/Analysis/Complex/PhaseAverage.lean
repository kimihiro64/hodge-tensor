/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

/-!
# Trace correction for a complex four-index array

Averaging a rank-one test over fourth roots of unity keeps the two
diagonal pairings, with the common diagonal counted only once. The
result gives the finite positivity calculation in the determinant
twist of Demailly and Skoda.
-/

set_option autoImplicit false

noncomputable section
namespace Complex

variable {i : Type*}

private def quarter (x : Fin 4) : Complex :=
  if x = 0 then 1 else if x = 1 then I else if x = 2 then -1 else -I

private theorem quarter_unit (x : Fin 4) : quarter x * star (quarter x) = 1 := by
  fin_cases x <;> simp [quarter, star_def, I_mul_I]

private def turn : Equiv.Perm (Fin 4) where
  toFun x := x + 1
  invFun x := x + 3
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private theorem quarter_turn (x : Fin 4) : quarter (turn x) = I * quarter x := by
  fin_cases x <;> simp [quarter, turn, I_mul_I]

private def pairPhase (z : i -> Fin 4) (p : Prod i i) : Complex :=
  quarter (z p.1) * star (quarter (z p.2))

private theorem pairPhase_unit (z : i -> Fin 4) (p : Prod i i) :
    pairPhase z p * star (pairPhase z p) = 1 := by
  rw [pairPhase, star_mul, star_star]
  calc
    _ = (quarter (z p.1) * star (quarter (z p.1))) *
        (quarter (z p.2) * star (quarter (z p.2))) := by ring
    _ = 1 := by rw [quarter_unit, quarter_unit, one_mul]

variable [DecidableEq i]

private def twist (t : i) : Equiv.Perm (i -> Fin 4) :=
  Equiv.piCongrRight (fun j => if j = t then turn else Equiv.refl _)

private def factor (t : i) (p : Prod i i) : Complex :=
  (if p.1 = t then I else 1) * star (if p.2 = t then I else 1)

private theorem pairPhase_twist (z : i -> Fin 4) (t : i) (p : Prod i i) :
    pairPhase (twist t z) p = factor t p * pairPhase z p := by
  have ht (j : i) : quarter (twist t z j) = (if j = t then I else 1) * quarter (z j) := by
    change quarter ((if j = t then turn else Equiv.refl _) (z j)) = _
    by_cases h : j = t
    next => rw [ite_eq_left h, ite_eq_left h, quarter_turn]
    next => rw [ite_eq_right h, ite_eq_right h, Equiv.refl_apply, one_mul]
  rw [pairPhase, ht, ht, star_mul, factor, pairPhase]
  ring

private theorem factor_at_first {a b : i} (h : Not (a = b)) (q : Prod i i)
    (he : factor a (a, b) = factor a q) : And (q.1 = a) (Not (q.2 = a)) := by
  have hn : Not ((1 : Real) = -1) := ne_of_gt (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one)
  have hv := congrArg Complex.im he
  by_cases h1 : q.1 = a <;> by_cases h2 : q.2 = a <;>
    simp [factor, star_def, Ne.symm h, h1, h2, hn] at hv
  next => exact And.intro h1 h2

private theorem factor_cases (p q : Prod i i) (h : forall t, factor t p = factor t q) :
    Or (p = q) (And (p.1 = p.2) (q.1 = q.2)) := by
  by_cases hp : p.1 = p.2
  next =>
    right
    refine And.intro hp ?_
    by_contra hq
    have f := factor_at_first hq p (h q.1).symm
    exact f.2 (hp.symm.trans f.1)
  next =>
    left
    have f := factor_at_first hp q (h p.1)
    have hv := congrArg Complex.im (h p.2)
    have h2 : q.2 = p.2 := by
      by_contra hq
      simp [factor, star_def, f.1, hp, hq] at hv
    exact Prod.ext f.1.symm h2.symm

variable [Fintype i]

private theorem pairPhase_vanish (p q : Prod i i) (hp : Not (p = q))
    (hq : Not (And (p.1 = p.2) (q.1 = q.2))) :
    Finset.univ.sum (fun z : i -> Fin 4 => pairPhase z p * star (pairPhase z q)) = 0 := by
  by_contra h
  apply Or.elim (factor_cases p q ?_) hp hq
  intro t
  let F := fun z : i -> Fin 4 => pairPhase z p * star (pairPhase z q)
  apply sub_eq_zero.mp
  have hn : Not (Finset.univ.sum F = 0) := h
  suffices (factor t p - factor t q) * Finset.univ.sum F = 0 from
    (mul_eq_zero.mp this).resolve_right hn
  rw [sub_mul, sub_eq_zero]
  conv => rhs; rw [<- Equiv.sum_comp (twist t) F]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hu : factor t q * star (factor t q) = 1 := by
    by_cases h1 : q.1 = t <;> by_cases h2 : q.2 = t <;>
      simp [factor, h1, h2, star_def, I_mul_I]
  dsimp only [F]
  rw [pairPhase_twist, pairPhase_twist, star_mul]
  calc
    _ = factor t q * star (factor t q) *
        (factor t p * (pairPhase z p * star (pairPhase z q))) := by rw [hu, one_mul]
    _ = _ := by ring

private theorem pairPhase_sum (p q : Prod i i) :
    Finset.univ.sum (fun z : i -> Fin 4 => pairPhase z p * star (pairPhase z q)) =
      if And (p.1 = p.2) (q.1 = q.2) then (Fintype.card (i -> Fin 4) : Complex)
      else if p = q then Fintype.card (i -> Fin 4) else 0 := by
  by_cases hd : And (p.1 = p.2) (q.1 = q.2)
  next =>
    rw [ite_eq_left hd]
    simp only [pairPhase, hd.1, hd.2, quarter_unit, star_one, one_mul]
    simp
  next =>
    rw [ite_eq_right hd]
    by_cases h : p = q
    next =>
      subst q
      simp only [pairPhase_unit, ite_true]
      simp
    next => rw [ite_eq_right h, pairPhase_vanish p q h hd]

private theorem diagonal_sum (T : Prod i i -> Complex) :
    Finset.univ.sum (fun p : Prod i i => if p.1 = p.2 then T p else 0) =
      Finset.univ.sum (fun a => T (a, a)) := by
  rw [Fintype.sum_prod_type]
  simp

private theorem phase_average (T : Prod i i -> Prod i i -> Complex) :
    Finset.univ.sum (fun z : i -> Fin 4 =>
      Finset.univ.sum (fun p => Finset.univ.sum (fun q =>
        pairPhase z p * star (pairPhase z q) * T p q))) =
    (Fintype.card (i -> Fin 4) : Complex) *
      (Finset.univ.sum (fun a => Finset.univ.sum (fun b => T (a, a) (b, b))) +
        Finset.univ.sum (fun p => if p.1 = p.2 then 0 else T p p)) := by
  have he (p q : Prod i i) :
      Finset.univ.sum (fun z : i -> Fin 4 =>
        pairPhase z p * star (pairPhase z q) * T p q) =
      (Fintype.card (i -> Fin 4) : Complex) *
        ((if p.1 = p.2 then (if q.1 = q.2 then T p q else 0) else 0) +
          (if p = q then (if p.1 = p.2 then 0 else T p q) else 0)) := by
    rw [<- Finset.sum_mul, pairPhase_sum]
    by_cases h : p = q
    next =>
      subst q
      by_cases ha : p.1 = p.2 <;> simp [ha]
    next =>
      by_cases ha : p.1 = p.2 <;> by_cases hb : q.1 = q.2 <;> simp [ha, hb, h]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (i -> Fin 4)))
    (t := (Finset.univ : Finset (Prod i i))), he,
    <- Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  congr 1
  next =>
    simp_rw [<- Finset.ite_sum_zero, diagonal_sum]
  next => simp

/-- The real part of the diagonal contraction plus the off-diagonal
trace is nonnegative if the rank-one tests are nonnegative. In
particular the shared diagonal is counted only once. -/
theorem phase_contraction_nonneg (T : Prod i i -> Prod i i -> Complex)
    (h : forall z : i -> Complex,
      0 <= (Finset.univ.sum (fun p => Finset.univ.sum (fun q =>
        (z p.1 * star (z p.2)) * star (z q.1 * star (z q.2)) * T p q))).re) :
    0 <= (Finset.univ.sum (fun a => Finset.univ.sum (fun b => T (a, a) (b, b))) +
      Finset.univ.sum (fun p => if p.1 = p.2 then 0 else T p p)).re := by
  have hn : 0 <= (Finset.univ.sum (fun z : i -> Fin 4 =>
      Finset.univ.sum (fun p => Finset.univ.sum (fun q =>
        pairPhase z p * star (pairPhase z q) * T p q)))).re := by
    rw [re_sum]
    exact Finset.sum_nonneg fun z _ => h (fun a => quarter (z a))
  rw [phase_average, mul_re, natCast_re, natCast_im, zero_mul, sub_zero] at hn
  have hpos : (0 : Real) < Fintype.card (i -> Fin 4) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hn hpos

omit [DecidableEq i] in
/-- Positivity of the corrected contraction with a full trace.
This is the array form of the Griffiths to Nakano determinant twist. -/
theorem trace_contraction_nonneg (T : Prod i i -> Prod i i -> Complex)
    (h : forall z : i -> Complex,
      0 <= (Finset.univ.sum (fun p => Finset.univ.sum (fun q =>
        (z p.1 * star (z p.2)) * star (z q.1 * star (z q.2)) * T p q))).re) :
    0 <= (Finset.univ.sum (fun a => Finset.univ.sum (fun b => T (a, a) (b, b))) +
      Finset.univ.sum (fun p => T p p)).re := by
  classical
  have hd (a : i) : 0 <= (T (a, a) (a, a)).re := by
    have ha := h (fun b => if a = b then 1 else 0)
    simpa [Fintype.sum_prod_type, apply_ite, ite_mul, mul_ite] using ha
  apply le_trans (phase_contraction_nonneg T h)
  rw [add_re, add_re]
  apply add_le_add_right
  rw [re_sum, re_sum]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : p.1 = p.2
  next =>
    rw [ite_eq_left hp, zero_re]
    have he : p = (p.2, p.2) := Prod.ext hp rfl
    rw [he]
    exact hd _
  next => rw [ite_eq_right hp]

end Complex

end
