/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.CompatibleBlocks
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExchangeTradeoff

/-!
# Joint cost when only compatible tuples are charged

Bound the actual weighted support before passing to the full power of
the total listed dimension. The rank charge uses the original memory.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

/-- The paid part of the joint comparison forces exponential weighted
support even if many high-dimensional local choices cannot coexist. -/
theorem support_threshold {M s : Nat} (hm : 21840 <= M) (hs : 0 < s)
    (bound : 3 * Real.log 2 < packedBill M 8 s) : 2^M < s^28 := by
  have big : (21840:Real) <= M := by exact_mod_cast hm
  have p : (0:Real) < M := by linarith only [big]
  have gap := Real.log_lt_log (by positivity : (0:Real) < (9/8)^5)
    (by norm_num : (9/8:Real)^5 < 2)
  rw [Real.log_pow, Nat.cast_ofNat] at gap
  have hi : Real.log 9 < 4 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0:Real) < 9)
      (by norm_num : (9:Real) < 2^4)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  unfold packedBill at bound
  rw [show (8:Nat)+1=9 by decide, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (Nat.cast_pos.mpr hs).ne'] at bound
  have cost := mul_lt_mul_of_pos_left bound p
  rw [mul_add, <- mul_assoc (M:Real) (_ / _) _, mul_comm (M:Real) (_ / _),
    div_mul_cancel_of_imp (fun t => (p.ne' t).elim)] at cost
  have two := Real.log_pos (by norm_num : (1:Real) < 2)
  have real : (2:Real)^M < (s:Real)^28 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    linarith only [cost, mul_lt_mul_of_pos_left gap p, hi, mul_le_mul_of_nonneg_right big two.le]
  exact_mod_cast real

/-- Passing back to the full power recovers the earlier list bound. -/
theorem dimension_of_support {D C s t q : Nat} (hq : 8 * t < q)
    (count : C = 8 * t * q + q ^ 2) (fits : s <= D ^ C) (hit : 2 ^ (q ^ 2 * t) < s ^ 28) :
    2^t < D^56 := by
  have qp : 0 < q := by omega
  have mon : 0 < s := Nat.pos_of_ne_zero (by
    intro he
    rw [he, zero_pow (by decide : Not (28 = 0))] at hit
    exact Nat.not_lt_zero _ hit)
  have cp : 0 < C := by rw [count]; positivity
  have dp : 0 < D := Nat.pos_of_ne_zero (by
    intro he
    rw [he, zero_pow cp.ne'] at fits
    omega)
  have cells : C <= 2*q^2 := by
    rw [count, two_mul]
    apply Nat.add_le_add_right
    rw [sq]
    exact Nat.mul_le_mul_right _ hq.le
  apply lt_of_not_ge
  intro small
  have upper : s^28 <= 2^(q^2*t) := by
    calc
      _ <= (D^C)^28 := Nat.pow_le_pow_left fits _
      _ <= (D^(2*q^2))^28 := Nat.pow_le_pow_left (Nat.pow_le_pow_right dp cells) _
      _ = (D^56)^(q^2) := by
        rw [<- pow_mul, <- pow_mul, show 2*q^2*28 = 56*q^2 by ring]
      _ <= (2^t)^(q^2) := Nat.pow_le_pow_left small _
      _ = _ := by rw [<- pow_mul, Nat.mul_comm t]
  exact hit.not_ge upper

end
end TensorGeometry.Classes

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {t : Nat}

/-- One scale for every representation. Only the slots that are
simultaneously possible for one message enter the packed bill. -/
def supportPrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  let M := Fintype.card K ^ 2 * t
  let C := Fintype.card (Cell t K)
  21840 <= M -> exchangePlacement M ->
    Exists fun w : Real => 0 < w /\ w <= 21/10 /\
    forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
      (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
      0 < m -> t^10 * r <= m -> (forall z, inClosure T r (S z) (scalar m A z)) ->
      let n := Fintype.card (Prod (Cell t K -> Fin m) (Msg t K))
      let D := Finset.univ.sum d
      let s := tupleMass d (compatible a d m S)
      let excluded := tupleMass d (fun b => Not (compatible a d m S b))
      0 < s /\ s + excluded = D^C /\ s <= D^C /\
      (forall h : Nat, 0 < h -> jointCost w (packedBill M h s)
        (rankBill M n (t^10) (294912*t^4))) /\
      (rankBill M n (t^10) (294912*t^4) <= 0 -> 2^M < s^28 /\ 2^t < D^56) /\
      (forall k : Nat, m <= 2 ^ (k * t) -> 2 ^ (13 * k + 10) <= t ->
        2^M < s^28 /\ 2^t < D^56)

set_option maxHeartbeats 1800000 in
-- Use the compatible wire list before selecting either packing or rank allowance.
theorem support_price {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    {R : Letter t K -> ZMod (2 ^ t) -> Complex} (tp : 0 < t) (size : 8 * t < Fintype.card K)
    (price : oneExchangePrice a A R (294912*t^4)) : supportPrice a A := by
  let M := Fintype.card K ^ 2 * t
  let C := Fintype.card (Cell t K)
  intro big place
  have enough : 780 <= M := by omega
  refine Exists.elim (place.tight enough) fun U hu => Exists.elim hu fun fin hf => ?_
  let _ : Fintype U := fin
  refine Exists.elim hf fun f h => Exists.elim h.2 fun w hw => ?_
  refine Exists.elim hw.2.2 fun i ha => Exists.elim ha fun b hb => ?_
  refine Exists.elim hb fun c hc => Exists.elim hc fun d hd => ?_
  refine Exists.elim hd fun e he => Exists.elim he fun p hp => ?_
  refine Exists.elim hp fun g hg => Exists.elim hg fun q hq => ?_
  refine Exists.elim hq fun z hz => Exists.elim hz fun u hu => Exists.elim hu fun v path => ?_
  refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro J inst dim T S m r hm hr hyp n D s excluded
  let y : Cell t K -> Fin m := fun _ => Fin.mk 0 hm
  have near := compatible_wires price J dim T S m r hm hr hyp
  have fits : s <= D^C := tupleMass_le dim (compatible a dim m S)
  have cost (j : Nat) (pos : 0 < j) :
      jointCost w (packedBill M j s) (rankBill M n (t^10) (294912*t^4)) :=
    joint_value f h.1 hw.1 (by omega) pos tp path.1 path.2 y near
  have cells : C = 8*t*Fintype.card K + Fintype.card K^2 := by
    simp [C, sq]
  have lower (paid : rankBill M n (t^10) (294912*t^4) <= 0) : 2^M < s^28 /\ 2^t < D^56 := by
    have hit := support_threshold big near.1 ((cost 8 (by decide)).three_bits hw.1 hw.2.1 paid)
    exact And.intro hit (dimension_of_support size cells fits hit)
  refine And.intro near.1 (And.intro (tupleMass_partition dim (compatible a dim m S))
    (And.intro fits (And.intro cost (And.intro lower ?_))))
  intro k small high
  have np : 0 < n := Fintype.card_pos_iff.mpr (Nonempty.intro (y,0))
  exact lower (paid_rank (by omega) (memory_paid high np (controller_bits size small)))

end
end FiniteChannel.Dyadic.Plane
