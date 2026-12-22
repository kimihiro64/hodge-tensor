/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PackedPrice

/-!
# Simultaneous prices for the packed product and the correction

Take the sum in spectral values on the same point. Each summand
keeps its own relative cap until after interpolation. There is no
rounding to a common upper bound.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

open Matrix.Joint

/-- Detour overhead minus the rank saving on the middle third. -/
def rankBill (M A u b : Nat) : Real :=
  13 / (M : Real) * Real.log A - (Real.log u - Real.log b) / 3

private theorem rank_interval {n m e u b : Nat} (hn : 0 < n) (hm : 0 < m)
    (he : 0 < e) (hu : 0 < u) (hb : 0 < b) (cap : u * e <= b * (n * m)) :
    Real.log e <= Real.log n + Real.log m - (Real.log u - Real.log b) := by
  have a : 0 < (u : Real) := Nat.cast_pos.mpr hu
  have c : 0 < (e : Real) := Nat.cast_pos.mpr he
  have d : 0 < (b : Real) := Nat.cast_pos.mpr hb
  have i : 0 < (n : Real) := Nat.cast_pos.mpr hn
  have j : 0 < (m : Real) := Nat.cast_pos.mpr hm
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hu he) : 0 < ((u * e : Nat) : Real))
    (Nat.cast_le.mpr cap)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul a.ne' c.ne',
    Real.log_mul d.ne' (mul_pos i j).ne', Real.log_mul i.ne' j.ne'] at h
  linarith only [h]

private theorem relative_rank {A B e M u b : Nat} {x : Real}
    (a : 0 < A) (c : 0 < B) (he : 0 < e) (hu : 0 < u) (hb : 0 < b)
    (hm : 0 < M) (cap : u * e <= b * (A*B)) (route : (M : Real) * (x - 2/3) <= 13) :
    1/3 * Real.log e + (1/3+1/3)*Real.log B + x * Real.log A <=
      rankBill M A u b + (Real.log B + Real.log A) := by
  have m := (Nat.cast_pos.mpr hm : (0:Real) < M)
  have d : x - 2/3 <= 13 / (M : Real) := by
    apply le_of_mul_le_mul_left _ m
    rw [mul_comm (M : Real) (_ / _), div_mul_cancel_of_imp (fun h => (m.ne' h).elim)]
    exact route
  have cost := mul_le_mul_of_nonneg_right d (Real.log_nonneg (Nat.one_le_cast.mpr a))
  unfold rankBill
  linarith only [cost, rank_interval a c he hu hb cap]

variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)

theorem rank_cap (hf : Monotone f) {w : Real} (hw : 0 < w)
    {a b c d p q : S} (x : X) (y : Y) {u budget e M : Nat}
    (hu : 0 < u) (hb : 0 < budget) (hm : 12 <= M)
    (geo : thirdDistances f w a b c d p q M)
    (H : Matrix (Prod X (Prod Y X)) (Fin e) Complex)
    (K : Matrix (Fin e) (Prod X (Prod Y X)) Complex)
    (cap : u * e <= budget * (Fintype.card (Prod Y X) * Fintype.card X)) :
    f (ofTensor (corners a b c d x y (H*K))) <=
      priceFactor w (rankBill M (Fintype.card (Prod Y X)) u budget) *
        straightValue f a b c d x y := by
  rcases Nat.eq_zero_or_pos e with zero | he
  next =>
    subst e
    have z : ofTensor (corners a b c d x y (H*K)) = 0 := by
      unfold ofTensor
      apply ofRep_zero
      intro v
      change corners a b c d x y (H*K) v = 0
      simp [corners, displayEntry, Matrix.mul_apply]
    rw [z, map_zero]
    exact bot_le
  next =>
    let r : Fin e := Fin.mk 0 he
    have h := correction_price f hf w a b c d p q x y r
    rw [Fintype.card_fin] at h
    have base := straight_unit_cost f hf w geo.1 geo.2.1 x y
    have first : ofTensor (corners a b c d x y (H*K)) <=
        ofTensor (correctionWires a b c d p q x y r) :=
      correction_restricts a b c d p q x y r H K
    refine (hf first).trans ((le_priceFactor_iff hw base.1 h.1).mpr ?_)
    have short := (thirds_bounds f hm geo).2.2.2
    have path := geo.2.2.2.2
    rw [h.2, base.2, path.1, path.2.1, path.2.2.1]
    apply relative_rank (Fintype.card_pos_iff.mpr (Nonempty.intro (y,x)))
      (Fintype.card_pos_iff.mpr (Nonempty.intro x)) he hu hb (by omega) cap
    rw [geo.1, path.2.2.1] at short
    linarith only [short]

variable {I : Type} [Fintype I] [DecidableEq I] {N : Nat} [NeZero N]

set_option maxHeartbeats 1600000 in
-- Expand both parts of the same computation before interpolation.
private theorem sum_cap (hf : Monotone f) {w : Real} (hw : 0 < w)
    {a b c d e p g q z u v : S} {M s r h t budget : Nat} (hm : 12 <= M)
    (hh : 0 < h) (ht : 0 < t) (hb : 0 < budget)
    (geo : thirdDistances f w a b c d p q M)
    (path : passDistances f w a b c d e p g q z u v M)
    (y : Y) (A) (ha : wireSum I N Y t budget s h r A) :
    f (ofTensor (corners a b c d (0 : I -> ZMod N) y A)) <=
      (priceFactor w (packedBill M h s) +
       priceFactor w (rankBill M (Fintype.card (Prod Y (I -> ZMod N))) t budget)) *
        straightValue f a b c d (0 : I -> ZMod N) y := by
  refine Exists.elim ha fun Z hz => Exists.elim hz fun inst hl => ?_
  let _ : Fintype Z := inst
  refine Exists.elim hl fun L hL => Exists.elim hL fun U hg => ?_
  refine Exists.elim hg fun G he => Exists.elim he fun j hH => ?_
  refine Exists.elim hH fun H hK => Exists.elim hK fun K data => ?_
  rw [data.2.2.2.2.2, corners_add, add_mul]
  refine (map_add_le f hf _ _).trans (add_le_add ?_ ?_)
  next =>
    exact packed_cap f hf hw (by omega) hh path y L U G data.1 data.2.1 data.2.2.1
  next =>
    exact rank_cap f hf hw _ y ht hb hm geo H K data.2.2.2.1

set_option maxHeartbeats 1200000 in
-- The row count precedes the spectral point and the summation.
theorem joint_cap (hf : Monotone f) {w : Real} (hw : 0 < w)
    {a b c d e p g q z u v : S} {M s h t budget : Nat} (hm : 12 <= M)
    (hh : 0 < h) (ht : 0 < t) (hb : 0 < budget)
    (geo : thirdDistances f w a b c d p q M)
    (path : passDistances f w a b c d e p g q z u v M)
    (y : Y) (near : wireComparison I N Y t budget s) :
    f (ofTensor (corners a b c d (0 : I -> ZMod N) y (crossing (I -> ZMod N) Y))) <=
      (priceFactor w (packedBill M h s) +
       priceFactor w (rankBill M (Fintype.card (Prod Y (I -> ZMod N))) t budget)) *
        straightValue f a b c d (0 : I -> ZMod N) y := by
  refine Exists.elim (near.2 h hh) fun rows data => ?_
  unfold corners
  exact power_price f hf a _ _ _ data.2 (sum_cap f hf hw hm hh ht hb geo path y)

end
end TensorGeometry.Classes
