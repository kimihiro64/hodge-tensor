/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CorrectionCost

/-!
# Eliminating the correction in the period exchange test

The memory estimate includes the control message. At the given
depth the rank allowance pays for the two slants of the correction,
so a strict excess must occur on the actual three-pass product.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

open Matrix.Joint

/-- The rank budget saves at least 39 times the controller bit rate
once the depth crosses an explicit sufficient threshold. -/
theorem allowance_gain {k t : Nat} (ht : 2 ^ (13 * k + 10) <= t) :
    2^(39*(2*k+1)) * (294912*t^4) <= t^10 := by
  have e : 2^(39*(2*k+1)) * 294912 <= t^6 := by
    calc
      _ <= 2^(39*(2*k+1)) * 2^19 :=
        Nat.mul_le_mul_left _ (by norm_num : 294912 <= 2^19)
      _ <= (2 ^ (13 * k + 10))^6 := by
        rw [<- pow_add, <- pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ <= t^6 := Nat.pow_le_pow_left ht 6
  rw [<- mul_assoc, show t^10 = t^6*t^4 from pow_add t 6 4]
  exact Nat.mul_le_mul_right _ e

/-- Turn independent integer dimension bounds into the joint log budget.
No limits or rounding of the allowed correction rank are needed. -/
theorem memory_paid {k t M A : Nat} (ht : 2 ^ (13 * k + 10) <= t)
    (ha : 0 < A) (hm : A <= 2^((2*k+1)*M)) :
    39 * Real.log A <= (M : Real) * (Real.log ((t^10 : Nat) : Real) -
      Real.log ((294912*t^4 : Nat) : Real)) := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hb : 0 < ((294912*t^4 : Nat) : Real) := by positivity
  have prod : A^39 * (294912*t^4)^M <= (t^10)^M := by
    calc
      _ <= (2^((2*k+1)*M))^39 * (294912*t^4)^M :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 39)
      _ = (2^(39*(2*k+1)) * (294912*t^4))^M := by
        rw [mul_pow ((2:Nat)^(39*(2*k+1))) (294912*t^4) M, <- pow_mul, <- pow_mul]
        rw [show ((2*k+1)*M)*39 = 39*(2*k+1)*M by ring]
      _ <= (t^10)^M := Nat.pow_le_pow_left (allowance_gain ht) M
  have step : (A : Real)^39 * ((294912*t^4 : Nat) : Real)^M <= ((t^10 : Nat) : Real)^M := by
    exact_mod_cast prod
  have lg := Real.log_le_log (by positivity) step
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  linarith only [lg]

variable {S Y I : Type} [Fintype S] [Fintype Y] [DecidableEq Y] [Fintype I]
    [DecidableEq I] {N : Nat} [NeZero N]

/-- One actual padded table, without an additive correction, exceeds
five fourths of straight transport at the indicated point. -/
def productExcess (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)
    (I : Type) (N : Nat) [Fintype I] [DecidableEq I] [NeZero N]
    (y : Y) (a b c d : S) (s h r : Nat) : Prop :=
  let D := I -> ZMod N
  let A := Prod Y D
  let n := Fintype.card A
  Exists fun Z : Type => Exists fun g : Fintype Z =>
    letI := g
    let l := Fintype.card Z
    Exists fun L : Matrix A (Prod Z (Fin r)) Complex =>
    Exists fun U : Matrix (Prod Z (Fin r)) A Complex =>
    Exists fun G : D -> D -> Matrix Z Z Complex =>
      n <= r*l /\ l < (h+1)*s /\ h*(r*l) < (h+1)*n /\ L * U = 1 /\
      5/4 * straightValue f a b c d (0 : D) y <
        f (ofTensor (corners a b c d (0 : D) y (wireProduct (wireStep L U G))))

set_option maxHeartbeats 1200000 in
-- Use the actual factorization and row dimension inside the existential comparison.
theorem product_of_expensive (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)
    (hf : Monotone f) {w : Real} (hw : 0 < w) (a b c d p q : S) (y : Y)
    {u budget M s h r : Nat} (hu : 0 < u) (hb : 0 < budget) (hM : 0 < M)
    (route : shortRoute f w a b c d p q M)
    (memory : 39 * Real.log (Fintype.card (Prod Y (I -> ZMod N))) <=
      (M : Real) * (Real.log u - Real.log budget))
    (cost : expensive f I N y a b c d u budget s h r
      (5/4 * straightValue f a b c d (0 : I -> ZMod N) y)) :
    productExcess f I N y a b c d s h r := by
  refine Exists.elim cost fun Z hz => Exists.elim hz fun g hl => ?_
  let _ : Fintype Z := g
  refine Exists.elim hl fun L hr => Exists.elim hr fun U hg => ?_
  refine Exists.elim hg fun G he => Exists.elim he fun e hH => ?_
  refine Exists.elim hH fun H hK => Exists.elim hK fun K data => ?_
  have saved := correction_short f hf hw a b c d p q (0 : I -> ZMod N) y hu hb hM
    route memory H K data.2.2.2.1
  have le := saved.trans ((one_mul _).symm.le.trans
    (mul_le_mul' (by apply NNReal.coe_le_coe.mp; norm_num : (1:NNReal) <= 5/4) le_rfl))
  exact Exists.intro Z (Exists.intro g (Exists.intro L (Exists.intro U (Exists.intro G
    (And.intro data.1 (And.intro data.2.1 (And.intro data.2.2.1
      (And.intro data.2.2.2.2.1 (data.2.2.2.2.2.resolve_right le.not_gt)))))))))

end
end TensorGeometry.Classes

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open TensorGeometry TensorGeometry.Classes Matrix.Joint

variable {K : Type} [Fintype K] [DecidableEq K] {t m k : Nat}

/-- Count all stored cells and the control message before charging
the detour. There are at most twice as many cells as message positions. -/
theorem controller_bits (size : 8 * t < Fintype.card K) (small : m <= 2 ^ (k * t)) :
    Fintype.card (Prod (Cell t K -> Fin m) (Msg t K)) <=
      2^((2*k+1)*(Fintype.card K ^ 2 * t)) := by
  let q := Fintype.card K
  have cells : 8 * t*q + q*q <= 2*(q*q) := by
    rw [two_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right q size.le) _
  simp only [Cell, Msg, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum,
    Fintype.card_fin, ZMod.card]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)) ?_
  rw [<- pow_mul, <- pow_mul, <- pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change k*t*(8 * t*q + q*q) + t*(q*q) <= (2*k+1)*(q^2*t)
  refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (k*t) cells) _) ?_
  exact le_of_eq (by ring)

/-- Every local realization with the indicated memory growth gives
an expensive three-pass product on every placement with these distances.
The row count precedes the choice of the point and the sites. -/
def productPrice (A : Fin (8 * t) -> ZMod (2 ^ t)) (K : Type) [Fintype K] [DecidableEq K] : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    let s := (Finset.univ.sum d) ^ Fintype.card (Cell t K)
    forall h : Nat, 0 < h -> Exists fun rows : Nat => 0 < rows /\
      forall k : Nat, m <= 2 ^ (k * t) -> 2 ^ (13 * k + 10) <= t ->
      forall (U : Type) [Fintype U] (f : RingHom (Classes.{0, 0, 0} U Complex) NNReal),
      Monotone f -> forall (a b c d p q : U) (y : Cell t K -> Fin m) (w : Real),
      0 < w -> w <= 3 -> thirdDistances f w a b c d p q (Fintype.card K ^ 2 * t) ->
        productExcess f (Prod K K) (2^t) y a b c d s h rows

set_option maxHeartbeats 1800000 in
-- The multiplied rank budget uses the actual two registers at all six sites.
theorem product_price {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (size : 8 * t < Fintype.card K) (spec : spectralPrice A (294912*t^4) K) :
    productPrice A K := by
  intro J _ dim T S m r hm hr hyp s h hh
  have both := spec J dim T S m r hm hr hyp
  refine Exists.elim (both.2 h hh) fun rows hw => Exists.intro rows (And.intro hw.1 ?_)
  intro k small high U _ f hf a b c d p q y w pos top dist
  have cutoff : 12 <= t := by
    have e := Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
      (by omega : 4 <= 13 * k + 10)
    exact le_trans (by norm_num : 12 <= (2:Nat)^4) (e.trans high)
  have tp : 0 < t := lt_of_lt_of_le (by decide) cutoff
  have qp : 0 < Fintype.card K := lt_trans (by positivity) size
  have big : 12 <= Fintype.card K ^ 2 * t :=
    le_trans cutoff (Nat.le_mul_of_pos_left t (Nat.pow_pos qp))
  have geo := thirds_bounds f big dist
  have gap := geo.1
  rw [Nat.cast_mul, Nat.cast_pow] at gap
  have hit := hw.2 U f hf a b c d y w pos.le top gap
  have card : 0 < Fintype.card (Prod (Cell t K -> Fin m) (Msg t K)) :=
    Fintype.card_pos_iff.mpr (Nonempty.intro (y,0))
  have paid := memory_paid high card (controller_bits size small)
  exact product_of_expensive (u := t^10) (budget := 294912*t^4) f hf pos a b c d p q y
    (by positivity) (by positivity)
    (lt_of_lt_of_le (by decide) big) geo.2 paid hit

end
end FiniteChannel.Dyadic.Plane
