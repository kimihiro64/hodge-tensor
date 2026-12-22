/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ForcedProduct
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PassRouting

/-!
# Excess cost on the short wires

At one spectral point compare the three-pass implementation with
straight transport. The straight row and external paths cancel.
Only the six short wires and the row padding can contribute excess.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

variable {S X Y Z : Type} [Fintype S] [Fintype X] [Fintype Y] [Fintype Z]
  (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)

/-- Scaled log value of a positive tensor class. -/
def wireCost (w : Real) (T : Classes.{0, 0, 0} S Complex) (v : Real) : Prop :=
  0 < (f T : Real) /\ w * Real.log (f T) = v

variable {f} in
theorem wireCost.mul {w u v : Real} {P Q : Classes.{0, 0, 0} S Complex}
    (p : wireCost f w P u) (q : wireCost f w Q v) : wireCost f w (P*Q) (u+v) := by
  unfold wireCost
  rw [map_mul, NNReal.coe_mul, Real.log_mul p.1.ne' q.1.ne', mul_add, p.2, q.2]
  exact And.intro (mul_pos p.1 q.1) rfl

theorem wireCost_pair (hf : Monotone f) (w : Real) (a b : S) (x : X) :
    wireCost f w (ofTensor (pairWire Complex a b x))
      (wireDist f w a b * Real.log (Fintype.card X)) := by
  have h := hf (one_le_shared Complex (fun s => Or (s = a) (s = b)) a (Or.inl rfl) x)
  rw [map_one] at h
  refine And.intro (NNReal.coe_pos.mpr (zero_lt_one.trans_le h)) ?_
  have e := bitPrice_shared f hf w (fun s => Or (s = a) (s = b)) a (Or.inl rfl) x
  unfold bitPrice at e
  rw [div_mul_eq_mul_div, <- mul_div_assoc] at e
  have nz : Not (Real.log 2 = 0) := (Real.log_pos one_lt_two).ne'
  have eq := congrArg (fun z : Real => z * Real.log 2) e
  rw [div_mul_cancel_of_imp (fun h => (nz h).elim),
    div_mul_cancel_of_imp (fun h => (nz h).elim)] at eq
  exact eq

/-- The row, short labels and full messages have separate lengths. -/
theorem wireCost_pass (hf : Monotone f) (w : Real) (a b c d z : S) (x : X)
    {r : Nat} (u : Z) (k : Fin r) :
    wireCost f w (ofTensor (passWires a b c d z x u k))
      (wireDist f w a c * Real.log r +
        (wireDist f w a z + wireDist f w c z) * Real.log (Fintype.card Z) +
        (wireDist f w b z + wireDist f w d z) * Real.log (Fintype.card X)) := by
  have price := (wireCost_pair f hf w c z u).mul
    ((wireCost_pair f hf w a c k).mul ((wireCost_pair f hf w a z u).mul
      ((wireCost_pair f hf w b z x).mul (wireCost_pair f hf w d z x))))
  rw [Fintype.card_fin] at price
  refine And.intro price.1 (price.2.trans ?_)
  ring

/-- Both long paths have length one. The six short edges together
have length at most one plus 78 divided by the message bit count. -/
def passDistances (w : Real) (a b c d e p h q z u v : S) (M : Nat) : Prop :=
  let D := wireDist f w
  D a c = 1 /\ D b d = 1 /\
  D a e + D e h + D h c = 1 /\
  (D b z + D p z) + (D p u + D q u) + (D q v + D d v) = 1 /\
  (M : Real) * ((D a z + D e z) + (D e u + D h u) + (D h v + D c v) - 1) <= 78

private theorem straight_cost (hf : Monotone f) (w : Real) {a b c d : S}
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

private theorem row_padding {r l n : Nat} (a : 0 < r) (b : 0 < l) (p : 0 < n)
    (hr : 8 * (r * l) < 9 * n) :
    Real.log r + Real.log l < Real.log (9/8) + Real.log n := by
  have key : (r : Real) * l < 9/8 * n := by
    have raw : 8 * ((r : Real) * l) < 9 * n := by exact_mod_cast hr
    linarith only [raw]
  rw [<- Real.log_mul (Nat.cast_pos.mpr a).ne' (Nat.cast_pos.mpr b).ne',
    <- Real.log_mul (by norm_num : Not ((9:Real)/8 = 0)) (Nat.cast_pos.mpr p).ne']
  exact Real.log_lt_log (by positivity) key

private theorem leftover {w R A L J X M : Real} (hw : 1 <= w)
    (hm : 0 < M) (hl : 0 <= L)
    (hit : w * Real.log (5/4) + (X+A) < R + J*L + X)
    (pad : R + L < Real.log (9/8) + A)
    (length : M * (J-1) <= 78) :
    M * Real.log (10/9) < 78 * L := by
  have pos := Real.log_pos (by norm_num : (1:Real) < 5/4)
  have scale := mul_le_mul_of_nonneg_right hw pos.le
  have split : Real.log (5/4) = Real.log (9/8) + Real.log (10/9) := by
    rw [<- Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have part : Real.log (10/9) < (J-1)*L := by
    linarith only [hit, pad, split, scale]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left part hm) ?_
  rw [<- mul_assoc]
  exact mul_le_mul_of_nonneg_right length hl

variable {I : Type} [Fintype I] [DecidableEq I] {N : Nat} [NeZero N] [DecidableEq Y]

set_option maxHeartbeats 2000000 in
-- The log comparison retains the actual implementing matrices and all fifteen wires.
/-- The relative gap after paying for padding has to be paid for by
the short register. Here the width bound includes every listed type. -/
theorem forced_width (hf : Monotone f) {w : Real} (hw : 0 < w)
    {a b c d e p h q z u v : S} {M s r : Nat} (hm : 0 < M)
    (path : passDistances f w a b c d e p h q z u v M)
    (y : Y) (hit : productExcess f I N y a b c d s 8 r) :
    (M : Real) * Real.log (10/9) < 78 * Real.log ((9*s : Nat) : Real) := by
  refine Exists.elim hit fun Z hz => Exists.elim hz fun F ht => ?_
  let _ : Fintype Z := F
  refine Exists.elim ht fun L hL => Exists.elim hL fun U hU => ?_
  refine Exists.elim hU fun G data => ?_
  let x := (0 : I -> ZMod N)
  let n := Fintype.card (Prod Y (I -> ZMod N))
  let l := Fintype.card Z
  have np : 0 < n := Fintype.card_pos_iff.mpr (Nonempty.intro (y,x))
  have pos : 0 < r*l := np.trans_le data.1
  have rp : 0 < r := Nat.pos_of_ne_zero fun eq => by rw [eq, zero_mul] at pos; omega
  have lp : 0 < l := Nat.pos_of_ne_zero fun eq => by rw [eq, mul_zero] at pos; omega
  let k := Fin.mk 0 rp
  let j : Z := Classical.choice (Fintype.card_pos_iff.mp lp)
  have upper := hf (product_pass_le a b c d e p h q z u v y j k L U G)
  have price := (wireCost_pass f hf w a b e p z x j k).mul
    ((wireCost_pass f hf w e p h q u x j k).mul (wireCost_pass f hf w h q c d v x j k))
  have strict := NNReal.coe_lt_coe.mpr (data.2.2.2.2.trans_le upper)
  rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat] at strict
  have base := straight_cost f hf w path.1 path.2.1 x y
  have key := mul_lt_mul_of_pos_left
    (Real.log_lt_log (mul_pos (by norm_num) base.1) strict) hw
  rw [Real.log_mul (by norm_num) base.1.ne', mul_add, base.2, price.2] at key
  let D := wireDist f w
  let J := (D a z + D e z) + (D e u + D h u) + (D h v + D c v)
  have scale : 1 <= w := path.1.symm.le.trans
    (labelPrice_bounds f hf hw.le (fun i => Or (i = a) (i = c)) a (Or.inl rfl)).2
  have ls : l < 9*s := data.2.1
  have pad := row_padding rp lp np data.2.2.1
  have ll : 0 <= Real.log l := Real.log_nonneg (by exact_mod_cast lp : (1:Real) <= l)
  refine lt_trans (leftover (R := Real.log r) (A := Real.log n) (J := J)
    (X := Real.log (Fintype.card (I -> ZMod N))) scale (Nat.cast_pos.mpr hm) ll ?_
      pad path.2.2.2.2) (mul_lt_mul_of_pos_left
      (Real.log_lt_log (Nat.cast_pos.mpr lp) (Nat.cast_lt.mpr ls)) (by norm_num))
  refine key.trans_le ?_
  apply le_of_eq
  have straight := congrArg (fun t => t * Real.log (r : Real)) path.2.2.1
  have external := congrArg (fun t => t * Real.log (Fintype.card (I -> ZMod N))) path.2.2.2.1
  dsimp only [J, D, l]
  linarith only [straight, external]

end
end TensorGeometry.Classes
