/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CostFrontier
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharpRectangle

/-!
# The dimension tradeoff on the original plane

Choose one occupied set before the representations and packing
parameters. Interpolate at that point and subtract the common straight
cost in log units. The two summands enter with their own prices.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

open Matrix.Joint

variable {S Y K : Type} [Fintype S] [Fintype Y] [DecidableEq Y]
    [Fintype K] [DecidableEq K] {t : Nat}

private theorem cross_value (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)
    (hf : Monotone f) (w : Real) (a b c d : S)
    {X : Type} [Fintype X] [DecidableEq X] (x : X) (y : Y)
    (gap : 4 <= (wireDist f w b c + wireDist f w a d -
      (wireDist f w b d + wireDist f w a c)) * (Real.log (Fintype.card X) / Real.log 2)) :
    let R := f (ofTensor (corners a b c d x y (crossing X Y)))
    0 < (R:Real) /\ 4 * Real.log 2 + w * Real.log (straightValue f a b c d x y) <=
      w * Real.log R := by
  constructor
  next =>
    rw [corners_crossing, map_mul, map_mul, NNReal.coe_mul, NNReal.coe_mul]
    have pos (i j : S) {Z : Type} [Fintype Z] (z : Z) :
        0 < (f (ofTensor (shared Complex (fun s => Or (s = i) (s = j)) z)) : Real) := by
      have h := hf (one_le_shared Complex (fun s => Or (s = i) (s = j)) i (Or.inl rfl) z)
      rw [map_one] at h
      exact NNReal.coe_pos.mpr (zero_lt_one.trans_le h)
    exact mul_pos (pos _ _ _) (mul_pos (pos _ _ _) (pos _ _ _))
  next =>
    have direct := (straight_price f hf w a b c d x y).2
    have cross := crossing_price f hf w a b c d x y
    unfold bitPrice at cross
    have lg := Real.log_pos (by norm_num : (1:Real) < 2)
    rw [div_mul_eq_mul_div] at direct cross
    have paid := mul_le_mul_of_nonneg_right
      (show 4 + w * Real.log (straightValue f a b c d x y) / Real.log 2 <=
        w * Real.log (f (ofTensor (corners a b c d x y (crossing X Y)))) / Real.log 2
        from by rw [direct, cross]; linarith only [gap]) lg.le
    rw [add_mul, div_mul_cancel_of_imp (fun h => (lg.ne' h).elim),
      div_mul_cancel_of_imp (fun h => (lg.ne' h).elim)] at paid
    exact paid

set_option maxHeartbeats 1400000 in
-- Keep the same multiplicative baseline on both network prices.
theorem joint_value (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)
    (hf : Monotone f) {w : Real} (hw : 0 < w) {a b c d e p g q z u v : S}
    {s h : Nat} (hm : 12 <= Fintype.card K ^ 2 * t)
    (hh : 0 < h) (ht : 0 < t)
    (geo : thirdDistances f w a b c d p q (Fintype.card K ^ 2 * t))
    (path : passDistances f w a b c d e p g q z u v (Fintype.card K ^ 2 * t))
    (y : Y) (near : wireComparison (Prod K K) (2^t) Y (t^10) (294912*t^4) s) :
    jointCost w (packedBill (Fintype.card K ^ 2 * t) h s)
      (rankBill (Fintype.card K ^ 2 * t)
        (Fintype.card (Prod Y (Prod K K -> ZMod (2^t)))) (t^10) (294912*t^4)) := by
  let x := (0 : Prod K K -> ZMod (2^t))
  have gap := (thirds_bounds f hm geo).1
  have size : Real.log (Fintype.card (Prod K K -> ZMod (2^t))) / Real.log 2 =
      (Fintype.card K : Real)^2 * t := by
    have nz : Not (Real.log 2 = 0) := (Real.log_pos one_lt_two).ne'
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow, Real.log_pow, Nat.cast_mul, <- mul_assoc,
      mul_div_assoc, div_self nz, mul_one, sq]
  rw [Nat.cast_mul, Nat.cast_pow, <- size] at gap
  have low := cross_value f hf w a b c d x y gap
  have high := joint_cap f hf hw hm hh (by positivity) (by positivity) geo path y near
  have base := (straight_price f hf w a b c d x y).1
  have hit := NNReal.coe_le_coe.mpr high
  rw [NNReal.coe_mul, NNReal.coe_add] at hit
  unfold jointCost
  apply le_of_mul_le_mul_right _ base
  refine le_trans ?_ hit
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) base) low.1).mp
  rw [Real.log_mul (Real.exp_pos _).ne' base.ne', Real.log_exp]
  apply le_of_mul_le_mul_left _ hw
  rw [mul_add, mul_comm w (_ / _), div_mul_cancel_of_imp (fun h => (hw.ne' h).elim)]
  exact low.2

end
end TensorGeometry.Classes

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint

variable {K : Type} [Fintype K] [DecidableEq K] {t : Nat}

/-- The full comparison with h free. The next two conclusions use
the actual memory cost or the stronger sufficient growth assumptions. -/
def tradeoffPrice (A : Fin (8 * t) -> ZMod (2 ^ t)) (K : Type)
    [Fintype K] [DecidableEq K] : Prop :=
  let M := Fintype.card K ^ 2 * t
  let C := Fintype.card (Cell t K)
  21840 <= M -> exchangePlacement M ->
    Exists fun w : Real => 0 < w /\ w <= 21/10 /\
    forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
      (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
      0 < m -> t^10 * r <= m -> (forall z, inClosure T r (S z) (scalar m A z)) ->
      let n := Fintype.card (Prod (Cell t K -> Fin m) (Msg t K))
      let D := Finset.univ.sum d
      (forall h : Nat, 0 < h -> jointCost w (packedBill M h (D^C))
        (rankBill M n (t^10) (294912*t^4))) /\
      (rankBill M n (t^10) (294912*t^4) <= 0 -> 2^t < D^56) /\
      (forall k : Nat, m <= 2 ^ (k * t) -> 2 ^ (13 * k + 10) <= t -> 2^t < D^56)

set_option maxHeartbeats 1800000 in
-- Select the common point before the lists, memory and padding parameter.
theorem tradeoff_price {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (tp : 0 < t) (size : 8 * t < Fintype.card K) (wire : wirePrice A (294912*t^4) K) :
    tradeoffPrice A K := by
  let M := Fintype.card K ^ 2 * t
  let C := Fintype.card (Cell t K)
  intro big place
  have enough : 780 <= M := by omega
  refine Exists.elim (place.tight enough) fun U hu => Exists.elim hu fun fin hf => ?_
  let _ : Fintype U := fin
  refine Exists.elim hf fun f h => Exists.elim h.2 fun w hw => ?_
  refine Exists.elim hw.2.2 fun a ha => Exists.elim ha fun b hb => ?_
  refine Exists.elim hb fun c hc => Exists.elim hc fun d hd => ?_
  refine Exists.elim hd fun e he => Exists.elim he fun p hp => ?_
  refine Exists.elim hp fun g hg => Exists.elim hg fun q hq => ?_
  refine Exists.elim hq fun z hz => Exists.elim hz fun u hu => Exists.elim hu fun v path => ?_
  refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro J inst dim T S m r hm hr hyp n D
  let y : Cell t K -> Fin m := fun _ => Fin.mk 0 hm
  have near := wire J dim T S m r hm hr hyp
  have cost (j : Nat) (pos : 0 < j) :
      jointCost w (packedBill M j (D^C)) (rankBill M n (t^10) (294912*t^4)) :=
    joint_value f h.1 hw.1 (by omega) pos tp path.1 path.2 y near
  have cells : C = 8*t*Fintype.card K + Fintype.card K^2 := by
    simp [C, sq]
  have lower (paid : rankBill M n (t^10) (294912*t^4) <= 0) : 2^t < D^56 := by
    have price := (cost 8 (by decide)).three_bits hw.1 hw.2.1 paid
    rw [cells] at price
    exact joint_threshold big size price
  refine And.intro cost (And.intro lower ?_)
  intro k small high
  have np : 0 < n := Fintype.card_pos_iff.mpr (Nonempty.intro (y,0))
  exact lower (paid_rank (by omega) (memory_paid high np (controller_bits size small)))

end
end FiniteChannel.Dyadic.Plane
