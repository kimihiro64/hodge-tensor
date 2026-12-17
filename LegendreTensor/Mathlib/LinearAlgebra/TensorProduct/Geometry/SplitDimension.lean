/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorCharge
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Dimension tests for two complementary contractions

Restrict the identity to each subalphabet and flatten in both orientations.
Two adjacent integer tests control the cost even at a nonintegral target.
The limitation applies to separate wire budgets, not to cancellation
between the actual arrays.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Exterior

variable {J H M N F : Type*} [Fintype J] [Fintype H] [Fintype M] [Fintype N]
    [CommSemiring F] [Nontrivial F]

open Classical in
/-- The straight branch costs one inner alphabet. The crossed branch
    needs at most a copy of its alphabet for each ordered pair of letters. -/
theorem split_dimension (D E : J -> M -> H -> F) (P Q : J -> N -> H -> F)
    (split : forall l j b a, (Finset.univ.sum fun m => D j m b * E l m a) +
      (Finset.univ.sum fun n => P j n a * Q l n b) =
        if And (l = j) (b = a) then 1 else 0)
    {d : Nat} (hd : d <= Fintype.card J) :
    d * Fintype.card H <= Fintype.card M + d * (d * Fintype.card N) := by
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) <= Fintype.card J by simpa using hd))
  let L : Matrix (Prod (Fin d) H) (Sum M (Prod (Fin d) (Prod (Fin d) N))) F :=
    Matrix.of fun x => Sum.elim (fun m => D (f x.1) m x.2)
      (fun z => if z.1 = x.1 then Q (f z.2.1) z.2.2 x.2 else 0)
  let R : Matrix (Sum M (Prod (Fin d) (Prod (Fin d) N))) (Prod (Fin d) H) F :=
    Matrix.of (Sum.elim (fun m y => E (f y.1) m y.2)
      (fun z y => if z.2.1 = y.1 then P (f z.1) z.2.2 y.2 else 0))
  have eq : L * R = 1 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have aux (i : Fin d) :
        (Finset.univ.sum fun z : Prod (Fin d) N =>
          L x (Sum.inr (i,z)) * R (Sum.inr (i,z)) y) =
        if i = x.1 then Finset.univ.sum (fun n => P (f i) n y.2 * Q (f y.1) n x.2) else 0 := by
      rw [Fintype.sum_prod_type]
      by_cases e : i = x.1
      case neg => simp [L, R, e]
      case pos =>
        rw [Finset.sum_eq_single y.1 (fun j _ ne => by simp [L, R, ne]) (by simp),
          ite_eq_left e]
        exact Finset.sum_congr rfl (fun n _ => by simp [L, R, e, mul_comm])
    simp only [aux, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (Finset.univ.sum fun m => D (f x.1) m x.2 * E (f y.1) m y.2) + _ = _
    rw [split, Matrix.one_apply]
    have test : And (f y.1 = f x.1) (x.2 = y.2) <-> x = y :=
      Iff.intro (fun h => Prod.ext (f.injective h.1).symm h.2) (fun e => by rw [e]; simp)
    exact if_congr test rfl rfl
  have h : Fintype.card (Prod (Fin d) H) <=
      Fintype.card (Sum M (Prod (Fin d) (Prod (Fin d) N))) := by
    refine card_le_of_surjective F (Matrix.toLin' L) ?_
    intro a
    refine Exists.intro (R.mulVec a) ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, eq, Matrix.one_mulVec]
  simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] using h

open Classical in
/-- Both orientations must hold at every width, using the same alphabets. -/
theorem split_widths (D E : J -> M -> H -> F) (P Q : J -> N -> H -> F)
    (split : forall l j b a, (Finset.univ.sum fun m => D j m b * E l m a) +
      (Finset.univ.sum fun n => P j n a * Q l n b) =
        if And (l = j) (b = a) then 1 else 0)
    {d : Nat} (hd : d <= Fintype.card J) :
    And (d * Fintype.card H <= Fintype.card M + d * (d * Fintype.card N))
      (d * Fintype.card H <= Fintype.card N + d * (d * Fintype.card M)) := by
  refine And.intro (split_dimension D E P Q split hd) (split_dimension P Q D E ?_ hd)
  intro l j b a
  rw [add_comm, split l j a b, eq_comm (a := a) (b := b)]

private theorem rank_sandwich {p m r d e : Real}
    (hp : 0 <= p) (hm : 0 <= m) (hd : 0 < d)
    (lo : d <= r) (hi : r <= e) (near : e <= 2*d)
    (left : d*r <= p*r*r + d*(d*m)) (right : e*r <= p*r*r + e*(e*m)) :
    1 <= p+m+p*m := by
  by_cases a : 1 <= p
  case pos => linarith only [a, hm, mul_nonneg hp hm]
  case neg =>
    by_cases b : 1 <= m
    case pos => linarith only [b, hp, mul_nonneg hp hm]
    case neg =>
      have hr := hd.trans_le lo
      have he := hr.trans_le hi
      have u : d*(1-m) <= p*r := by
        apply le_of_mul_le_mul_right _ hr
        linarith only [left, mul_le_mul_of_nonneg_right lo (mul_nonneg hd.le hm)]
      have v : r*(1-p) <= e*m := by
        apply le_of_mul_le_mul_right _ he
        linarith only [right, mul_le_mul_of_nonneg_right hi (mul_nonneg hp hr.le)]
      have w : r*(1-p) <= 2*d*m := v.trans (mul_le_mul_of_nonneg_right near hm)
      have z := mul_le_mul u w (mul_nonneg hr.le (sub_nonneg.mpr (lt_of_not_ge a).le))
        (mul_nonneg hp hr.le)
      apply le_of_mul_le_mul_right _ (mul_pos hd hr)
      linarith only [z]

private theorem integer_to_real {q : Nat} {u v r : Real}
    (hu : 0 <= u) (hv : 0 <= v) (lo : 1 <= r) (hi : r <= q)
    (test : forall d : Nat, d <= q -> (d : Real) <= u + d*(d*v)) :
    1 <= u/r + v*r + u/r*(v*r) := by
  let d := Nat.floor r
  let e := min (d+1) q
  have hr := zero_lt_one.trans_le lo
  have hd : 1 <= d := by simpa only [Nat.floor_one] using Nat.floor_mono lo
  have dl : 1 <= (d : Real) := by simpa only [Nat.cast_one] using Nat.cast_le.mpr hd
  have dh : (d : Real) <= r := Nat.floor_le hr.le
  have el : r <= (e : Real) := by
    rcases min_choice (d+1) q with small | large
    case inl =>
      rw [show e = d+1 from small, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one r).le
    case inr => rw [show e = q from large]; exact hi
  have cap : (e : Real) <= ((d+1 : Nat) : Real) := Nat.cast_le.mpr (min_le_left _ _)
  rw [Nat.cast_add, Nat.cast_one] at cap
  have near : (e : Real) <= 2*d := by linarith only [dl, cap]
  have scaled (n : Nat) (hn : n <= q) : (n : Real)*r <= u/r*r*r + n*(n*(v*r)) := by
    rw [show u/r*r = u from ((div_eq_iff hr.ne').mp rfl).symm]
    linarith only [mul_le_mul_of_nonneg_right (test n hn) hr.le]
  exact rank_sandwich (div_nonneg hu hr.le) (mul_nonneg hv hr.le)
    (zero_lt_one.trans_le dl) dh el near
    (scaled d (Nat.cast_le.mp (dh.trans hi))) (scaled e (min_le_right _ _))

/-- Integer subalphabet tests in both directions give a continuous
    obstruction throughout the entire transport interval. -/
theorem ratio_floor {q : Nat} {u v r : Real}
    (hu : 0 <= u) (hv : 0 <= v) (hr : 0 < r) (lo : 1 <= q*r) (hi : r <= q)
    (test : forall d : Nat, d <= q ->
      And ((d : Real) <= u + d*(d*v)) ((d : Real) <= v + d*(d*u))) :
    1 <= u/r + v*r + u/r*(v*r) := by
  rcases le_total 1 r with a | b
  case inl => exact integer_to_real hu hv a hi (fun d h => (test d h).1)
  case inr =>
    have e := integer_to_real hv hu ((one_le_div hr).mpr b) (by
      apply le_of_mul_le_mul_right _ hr
      rw [show 1/r*r = 1 from ((div_eq_iff hr.ne').mp rfl).symm]
      exact lo : (1 : Real)/r <= q)
      (fun d h => (test d h).2)
    rw [one_div, div_inv_eq_mul, <- div_eq_mul_inv] at e
    linarith only [e]

private theorem half_mass {p m x y : Real} (hp : 0 < p) (hm : 0 < m)
    (lp : p <= 1) (lm : m <= 1) (hx : x+x <= 1) (hy : y <= 1)
    (test : 1 <= p+m+p*m) : 1 < pairMass p m x y := by
  let a := Real.exp (x * Real.log p)
  let b := Real.exp (y * Real.log m)
  have h : p <= a*a := by
    have e := mul_le_mul_of_nonpos_right hx (Real.log_nonpos hp.le lp)
    rw [one_mul, add_mul] at e
    have v := Real.exp_le_exp.mpr e
    rw [Real.exp_log hp, Real.exp_add] at v
    exact v
  have g : m <= b := by
    have e := mul_le_mul_of_nonpos_right hy (Real.log_nonpos hm.le lm)
    rw [one_mul] at e
    exact (Real.exp_log hm).symm.le.trans (Real.exp_le_exp.mpr e)
  apply lt_of_not_ge
  intro bad
  change a+b <= 1 at bad
  have mb : m <= 1-a := by linarith only [bad, g]
  have prod := mul_le_mul h mb hm.le (mul_self_nonneg a)
  have gap := mul_pos (show 0 < a from Real.exp_pos _) (sq_pos_of_pos (hm.trans_le mb))
  linarith only [gap, test, h, mb, prod]

/-- After fully charging both separate budgets, even fractional powers
    with total exponent at most one cannot attain the target mass. -/
theorem pairMass_gt_one {p m x y : Real} (hp : 0 < p) (hm : 0 < m)
    (hx : 0 <= x) (hy : 0 <= y) (total : x+y <= 1)
    (test : 1 <= p+m+p*m) : 1 < pairMass p m x y := by
  by_cases lp : 1 <= p
  case pos =>
    have h := Real.one_le_exp (mul_nonneg hx (Real.log_nonneg lp))
    exact lt_of_le_of_lt h (lt_add_of_pos_right _ (Real.exp_pos _))
  case neg =>
    by_cases lm : 1 <= m
    case pos =>
      have h := Real.one_le_exp (mul_nonneg hy (Real.log_nonneg lm))
      exact lt_of_le_of_lt h (lt_add_of_pos_left _ (Real.exp_pos _))
    case neg =>
      rcases le_total x y with a | b
      case inl =>
        exact half_mass hp hm (lt_of_not_ge lp).le (lt_of_not_ge lm).le
          (by linarith only [a, total]) (by linarith only [hx, total]) test
      case inr =>
        rw [pairMass, add_comm]
        exact half_mass hm hp (lt_of_not_ge lm).le (lt_of_not_ge lp).le
          (by linarith only [b, total]) (by linarith only [hy, total]) (by linarith only [test])

open Classical in
/-- No choice of the two complementary contractions, field or positive
    auxiliary widths yields strict gain through the separate wire estimates.
    This does not constrain the price of a joint evaluation of the arrays. -/
theorem split_no_gain [Nonempty H] [Nonempty M] [Nonempty N]
    (D E : J -> M -> H -> F) (P Q : J -> N -> H -> F)
    (split : forall l j b a, (Finset.univ.sum fun m => D j m b * E l m a) +
      (Finset.univ.sum fun n => P j n a * Q l n b) =
        if And (l = j) (b = a) then 1 else 0)
    {r x y : Real} (hr : 0 < r) (lo : 1 <= Fintype.card J * r) (hi : r <= Fintype.card J)
    (hx : 0 <= x) (hy : 0 <= y) (total : x+y <= 1) :
    1 < pairMass (((Fintype.card M : Real) / Fintype.card H) / r)
      (((Fintype.card N : Real) / Fintype.card H) * r) x y := by
  have hp : 0 < (Fintype.card H : Real) := Nat.cast_pos.mpr Fintype.card_pos
  have hu :=
    div_pos (Nat.cast_pos.mpr (show 0 < Fintype.card M from Fintype.card_pos)) hp
  have hv :=
    div_pos (Nat.cast_pos.mpr (show 0 < Fintype.card N from Fintype.card_pos)) hp
  refine pairMass_gt_one (div_pos hu hr) (mul_pos hv hr) hx hy total
    (ratio_floor hu.le hv.le hr lo hi ?_)
  intro d hd
  have scale (a b : Nat) (h : d * Fintype.card H <= a + d * (d*b)) :
      (d : Real) <= (a : Real) / Fintype.card H + d*(d*((b : Real)/Fintype.card H)) := by
    have e : ((d * Fintype.card H : Nat) : Real) <= ((a + d * (d*b) : Nat) : Real) :=
      Nat.cast_le.mpr h
    simp only [Nat.cast_mul, Nat.cast_add] at e
    rw [<- mul_div_assoc, <- mul_div_assoc, <- add_div]
    apply le_of_mul_le_mul_right _ hp
    rw [show ((a : Real) + d*(d*b)) / Fintype.card H * Fintype.card H = _ from
      ((div_eq_iff hp.ne').mp rfl).symm]
    exact e
  have w := split_widths D E P Q split hd
  exact And.intro (scale _ _ w.1) (scale _ _ w.2)

end TensorGeometry.Exterior

end
