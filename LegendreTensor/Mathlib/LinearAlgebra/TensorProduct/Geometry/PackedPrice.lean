/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PassPrice

/-!
# Relative cost before the exchange sum

Keep row padding and slot detours at the same scale. The resulting
cap is uniform over all actual matrices at a fixed choice of padding.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

open Matrix.Joint

/-- Relative value at scale w corresponding to the scaled log cost b. -/
def priceFactor (w b : Real) : NNReal :=
  NNReal.mk (Real.exp (b/w)) (Real.exp_pos _).le

theorem le_priceFactor_iff {w b : Real} {p q : NNReal} (hw : 0 < w)
    (hp : 0 < (p : Real)) (hq : 0 < (q : Real)) :
    q <= priceFactor w b * p <-> w * Real.log q <= b + w * Real.log p := by
  rw [<- NNReal.coe_le_coe, NNReal.coe_mul]
  change (q : Real) <= Real.exp (b/w) * (p : Real) <-> _
  rw [<- Real.log_le_log_iff hq (mul_pos (Real.exp_pos _) hp),
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  have e : w * (b/w + Real.log p) = b + w * Real.log p := by
    rw [mul_add, mul_comm w (b/w), div_mul_cancel_of_imp (fun h => (hw.ne' h).elim)]
  rw [<- e]
  exact Iff.intro (fun h => mul_le_mul_of_nonneg_left h hw.le)
    (fun h => le_of_mul_le_mul_left h hw)

/-- Full row and slot overhead. Increasing h improves the first
term and raises the second. -/
def packedBill (M h s : Nat) : Real :=
  Real.log (((h+1 : Nat) : Real) / h) +
    78 / (M : Real) * Real.log (((h+1)*s : Nat) : Real)

private theorem padding {r l n h : Nat} (a : 0 < r) (b : 0 < l) (p : 0 < n) (hh : 0 < h)
    (hr : h * (r * l) < (h + 1) * n) :
    Real.log r + Real.log l < Real.log (((h+1 : Nat) : Real) / h) + Real.log n := by
  have key : (r : Real) * l < ((h+1 : Nat) : Real) / h * n := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg h : (0:Real) <= h)
    rw [<- mul_assoc (h : Real) (_ / _), mul_comm (h : Real) (_ / _),
      div_mul_cancel_of_imp (fun t => ((Nat.cast_pos.mpr hh : (0:Real) < h).ne' t).elim)]
    exact_mod_cast hr
  rw [<- Real.log_mul (Nat.cast_pos.mpr a).ne' (Nat.cast_pos.mpr b).ne',
    <- Real.log_mul (by positivity) (Nat.cast_pos.mpr p).ne']
  exact Real.log_lt_log (by positivity) key

variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y]
  (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)

theorem straight_unit_cost (hf : Monotone f) (w : Real) {a b c d : S}
    (h : wireDist f w a c = 1) (k : wireDist f w b d = 1) (x : X) (y : Y) :
    0 < (straightValue f a b c d x y : Real) /\
    w * Real.log (straightValue f a b c d x y) =
      Real.log (Fintype.card X) + Real.log (Fintype.card (Prod Y X)) := by
  have t := (wireCost_pair f hf w b d x).mul
    ((wireCost_pair f hf w a c y).mul (wireCost_pair f hf w a c x))
  unfold wireCost at t
  have px := Fintype.card_pos_iff.mpr (Nonempty.intro x)
  have py := Fintype.card_pos_iff.mpr (Nonempty.intro y)
  simp only [h, k, one_mul, map_mul] at t
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr py).ne'
    (Nat.cast_pos.mpr px).ne']
  exact t

private theorem overhead {M l s h r n : Nat} {J : Real}
    (hm : 0 < M) (hh : 0 < h) (np : 0 < n) (rp : 0 < r) (lp : 0 < l)
    (pad : h * (r * l) < (h + 1) * n) (slots : l < (h + 1) * s)
    (route : (M : Real) * (J - 1) <= 78) :
    Real.log r + J * Real.log l <= packedBill M h s + Real.log n := by
  have dl : 0 <= Real.log l := Real.log_nonneg (by exact_mod_cast lp : (1:Real) <= l)
  have d : J-1 <= 78/(M:Real) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:Real) < M)
    rw [mul_comm (M:Real) (_ / _),
      div_mul_cancel_of_imp (fun t => ((Nat.cast_pos.mpr hm : (0:Real) < M).ne' t).elim)]
    exact route
  have bound := mul_le_mul_of_nonneg_right d dl
  have step := mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr lp)
    (Nat.cast_le.mpr slots.le)) (by positivity : (0:Real) <= 78 / M)
  unfold packedBill
  linarith only [padding rp lp np hh pad, bound, step]

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
  {N : Nat} [NeZero N] [DecidableEq Y]

set_option maxHeartbeats 1800000 in
-- Keep the original table and its three repetitions in the same price calculation.
theorem packed_cap (hf : Monotone f) {w : Real} (hw : 0 < w)
    {a b c d e p g q z u v : S} {M s r h : Nat} (hm : 0 < M) (hh : 0 < h)
    (path : passDistances f w a b c d e p g q z u v M) (y : Y)
    (L : Matrix (Prod Y (I -> ZMod N)) (Prod Z (Fin r)) Complex)
    (U : Matrix (Prod Z (Fin r)) (Prod Y (I -> ZMod N)) Complex)
    (G : (I -> ZMod N) -> (I -> ZMod N) -> Matrix Z Z Complex)
    (fits : Fintype.card (Prod Y (I -> ZMod N)) <= r * Fintype.card Z)
    (slots : Fintype.card Z < (h+1)*s)
    (pad : h * (r * Fintype.card Z) < (h+1)*Fintype.card (Prod Y (I -> ZMod N))) :
    f (ofTensor (corners a b c d (0 : I -> ZMod N) y (wireProduct (wireStep L U G)))) <=
      priceFactor w (packedBill M h s) * straightValue f a b c d (0 : I -> ZMod N) y := by
  let x := (0 : I -> ZMod N)
  let n := Fintype.card (Prod Y (I -> ZMod N))
  let l := Fintype.card Z
  have np : 0 < n := Fintype.card_pos_iff.mpr (Nonempty.intro (y,x))
  have pos : 0 < r*l := np.trans_le fits
  have rp : 0 < r := Nat.pos_of_ne_zero fun eq => by rw [eq, zero_mul] at pos; omega
  have lp : 0 < l := Nat.pos_of_ne_zero fun eq => by rw [eq, mul_zero] at pos; omega
  let k := Fin.mk 0 rp
  let j : Z := Classical.choice (Fintype.card_pos_iff.mp lp)
  have upper := hf (product_pass_le a b c d e p g q z u v y j k L U G)
  have price := (wireCost_pass f hf w a b e p z x j k).mul
    ((wireCost_pass f hf w e p g q u x j k).mul (wireCost_pass f hf w g q c d v x j k))
  have base := straight_unit_cost f hf w path.1 path.2.1 x y
  refine upper.trans ((le_priceFactor_iff hw base.1 price.1).mpr ?_)
  rw [price.2, base.2]
  have straight := congrArg (fun t => t * Real.log (r : Real)) path.2.2.1
  have external := congrArg (fun t => t * Real.log (Fintype.card (I -> ZMod N))) path.2.2.2.1
  have joint := overhead hm hh np rp lp pad slots path.2.2.2.2
  dsimp only [n, l] at joint
  linarith only [straight, external, joint]

end
end TensorGeometry.Classes
