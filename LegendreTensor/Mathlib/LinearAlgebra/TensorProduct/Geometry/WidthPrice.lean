/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PassPrice

/-!
# Exponential local dimension from a shared placement

The placement assumption concerns only finite complex tensors. Once
that point is supplied the bound holds for every simultaneous local
representation with the specified error and memory.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

/-- A single monotone point must realize the correction and all three
packed passes. The sites belong to the same finite set. -/
def exchangePlacement (M : Nat) : Prop :=
  Exists fun S : Type => Exists fun inst : Fintype S =>
    letI := inst
    Exists fun f : RingHom (Classes.{0, 0, 0} S Complex) NNReal =>
    Monotone f /\ Exists fun w : Real => 0 < w /\ w <= 3 /\
    Exists fun a : S => Exists fun b : S => Exists fun c : S => Exists fun d : S =>
    Exists fun e : S => Exists fun p : S => Exists fun h : S => Exists fun q : S =>
    Exists fun z : S => Exists fun u : S => Exists fun v : S =>
      thirdDistances f w a b c d p q M /\ passDistances f w a b c d e p h q z u v M

private theorem clear_padding {t Q C D : Nat}
    (hc : 0 < C) (cells : C <= 2 * Q)
    (size : 2184 * 1093 <= Q * t)
    (cost : ((Q*t : Nat) : Real) * Real.log (10/9) <
      78 * Real.log ((9*D^C : Nat) : Real)) :
    2^t < D^1093 := by
  have pos : (0 : Real) < Q*t := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2184 * 1093) size)
  have lp := Real.log_pos (by norm_num : (1:Real) < 10/9)
  have two := Real.log_pos (by norm_num : (1:Real) < 2)
  rw [Nat.cast_mul] at cost
  have dp : 0 < D := by
    by_contra bad
    have nonpos := le_of_not_gt bad
    have zero : D = 0 := Nat.eq_zero_of_le_zero nonpos
    rw [zero, zero_pow hc.ne', mul_zero, Nat.cast_zero, Real.log_zero, mul_zero] at cost
    exact (mul_pos pos lp).not_ge cost.le
  have logD : 0 <= Real.log D := Real.log_nonneg (by exact_mod_cast dp : (1:Real) <= D)
  have lo : Real.log 2 < 7 * Real.log (10/9) := by
    have h := Real.log_lt_log (by norm_num : (0:Real) < 2)
      (by norm_num : (2:Real) < (10/9)^7)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  have hi : Real.log 9 < 4 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0:Real) < 9)
      (by norm_num : (9:Real) < 2^4)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num)
    (by positivity), Real.log_pow] at cost
  have big : (2184:Real)*1093 <= Q*t := by exact_mod_cast size
  have count : (C : Real) <= 2 * Q := by exact_mod_cast cells
  have needed : (t : Real) * Real.log 2 < 1093 * Real.log D := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg Q : (0:Real) <= Q)
    linarith only [mul_lt_mul_of_pos_left lo pos, hi, cost,
      mul_le_mul_of_nonneg_right big two.le, mul_le_mul_of_nonneg_right count logD]
  have real : (2:Real)^t < (D:Real)^1093 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    exact needed
  exact_mod_cast real

/-- The extra nine slots are absorbed at the specified finite scale. -/
theorem width_threshold {q t D : Nat} (ht : 1024 <= t) (hq : 8 * t < q)
    (cost : ((q^2*t : Nat) : Real) * Real.log (10/9) <
      78 * Real.log ((9*D^(8*t*q+q^2) : Nat) : Real)) :
    2^t < D^1093 := by
  have qq : 8192 <= q := by omega
  have qp : 0 < q := by omega
  refine clear_padding (Q := q^2) (C := 8*t*q+q^2) (by positivity) ?_ ?_ cost
  next =>
    rw [two_mul]
    apply Nat.add_le_add_right
    rw [sq]
    exact Nat.mul_le_mul_right _ hq.le
  next =>
    exact le_trans (by norm_num : 2184*1093 <= 8192^2*1024)
      (Nat.mul_le_mul (Nat.pow_le_pow_left qq 2) ht)

end
end TensorGeometry.Classes

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint

variable {K : Type} [Fintype K] [DecidableEq K] {t : Nat}

/-- Total listed dimension is exponential at every sufficiently deep
test admitting the placement, even with arbitrary repeated blocks. -/
def widthPrice (A : Fin (8 * t) -> ZMod (2 ^ t)) (K : Type) [Fintype K] : Prop :=
  exchangePlacement (Fintype.card K ^ 2 * t) ->
  forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r k : Nat),
    0 < m -> t^10 * r <= m -> m <= 2 ^ (k * t) -> 2 ^ (13 * k + 10) <= t ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    2^t < (Finset.univ.sum d)^1093

set_option maxHeartbeats 1500000 in
-- The comparison and all template inputs are those from the original plane.
theorem width_price {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (size : 8 * t < Fintype.card K) (price : productPrice A K) :
    widthPrice A K := by
  intro place J inst dim T S m r k hm hr small high hyp
  have scale : 1024 <= t := le_trans (by norm_num : 1024 <= (2:Nat)^10)
    ((Nat.pow_le_pow_right (by decide) (by omega : 10 <= 13*k+10)).trans high)
  have tp : 0 < t := by omega
  have qp : 0 < Fintype.card K := by omega
  refine Exists.elim (price J dim T S m r hm hr hyp 8 (by decide)) fun rows data => ?_
  refine Exists.elim place fun U hu => Exists.elim hu fun fin hf => ?_
  let _ : Fintype U := fin
  refine Exists.elim hf fun f h => Exists.elim h.2 fun w hw => ?_
  refine Exists.elim hw.2.2 fun a ha => Exists.elim ha fun b hb => ?_
  refine Exists.elim hb fun c hc => Exists.elim hc fun d hd => ?_
  refine Exists.elim hd fun e he => Exists.elim he fun p hp => ?_
  refine Exists.elim hp fun g hg => Exists.elim hg fun q hq => ?_
  refine Exists.elim hq fun z hz => Exists.elim hz fun u hu => Exists.elim hu fun v path => ?_
  let y : Cell t K -> Fin m := fun _ => Fin.mk 0 hm
  have hit := data.2 k small high U f h.1 a b c d p q y w hw.1 hw.2.1 path.1
  have cost := forced_width f h.1 hw.1 (M := Fintype.card K ^ 2 * t) (by positivity) path.2 y hit
  have bound : Fintype.card (Cell t K) = 8*t*Fintype.card K + Fintype.card K^2 := by
    simp [Cell, sq]
  rw [bound] at cost
  exact width_threshold scale size cost

end
end FiniteChannel.Dyadic.Plane
