/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireRouting

/-!
# Spectral cost of a correction

Use natural logarithms on both sides of the comparison. The middle
wire carries the dimension of the actual factorization. A shorter
middle alphabet pays for the detours on the outer edges.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

private def measured (w : Real) (v : NNReal) (cost : Real) : Prop :=
  0 < (v : Real) /\ w * Real.log v = cost

private theorem measured_mul {w x y : Real} {u v : NNReal}
    (h : measured w u x) (k : measured w v y) : measured w (u*v) (x+y) := by
  unfold measured
  rw [NNReal.coe_mul, Real.log_mul h.1.ne' k.1.ne', mul_add, h.2, k.2]
  exact And.intro (mul_pos h.1 k.1) rfl

variable {S X Y R : Type} [Fintype S] [Fintype X] [Fintype Y] [Fintype R]
    (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)

private theorem measured_wire (hf : Monotone f) (w : Real) (a b : S) (x : X) :
    measured w (f (ofTensor (pairWire Complex a b x)))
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

private theorem measured_straight (hf : Monotone f) (w : Real) (a b c d : S) (x : X) (y : Y) :
    measured w (straightValue f a b c d x y)
      (wireDist f w b d * Real.log (Fintype.card X) +
        wireDist f w a c * Real.log (Fintype.card (Prod Y X))) := by
  have h := measured_mul (measured_wire f hf w b d x)
    (measured_mul (measured_wire f hf w a c y) (measured_wire f hf w a c x))
  have hx : 0 < (Fintype.card X : Real) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (Nonempty.intro x))
  have hy : 0 < (Fintype.card Y : Real) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (Nonempty.intro y))
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hy.ne' hx.ne', mul_add]
  exact h

/-- The correction network pays for the middle index once and for
two edges of each of the two outer alphabets. -/
theorem correction_price (hf : Monotone f) (w : Real) (a b c d p q : S)
    (x : X) (y : Y) (r : R) :
    let v := f (ofTensor (correctionWires a b c d p q x y r))
    0 < (v : Real) /\ w * Real.log v =
      wireDist f w p q * Real.log (Fintype.card R) +
      (wireDist f w b p + wireDist f w d q) * Real.log (Fintype.card X) +
      (wireDist f w a p + wireDist f w c q) * Real.log (Fintype.card (Prod Y X)) := by
  have h := measured_mul (measured_wire f hf w p q r)
    (measured_mul (measured_wire f hf w b p x)
      (measured_mul (measured_wire f hf w a p (y,x))
        (measured_mul (measured_wire f hf w d q x) (measured_wire f hf w c q (y,x)))))
  have e : f (ofTensor (correctionWires a b c d p q x y r)) =
      f (ofTensor (pairWire Complex p q r)) * (f (ofTensor (pairWire Complex b p x)) *
        (f (ofTensor (pairWire Complex a p (y,x))) * (f (ofTensor (pairWire Complex d q x)) *
          f (ofTensor (pairWire Complex c q (y,x)))))) := by
    simp only [<- map_mul]
    rfl
  dsimp only
  rw [e, h.2]
  refine And.intro h.1 ?_
  ring

private theorem rank_saving {n m e u b : Nat} (hn : 0 < n) (hm : 0 < m)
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

variable [DecidableEq X] [DecidableEq Y]

/-- A comparison with the straight wires under an arbitrary positive
rank allowance. The two outer detours share one saving. -/
theorem correction_le (hf : Monotone f) {w : Real} (hw : 0 < w)
    (a b c d p q : S) (x : X) (y : Y) {u budget e : Nat}
    (hu : 0 < u) (hb : 0 < budget)
    (H : Matrix (Prod X (Prod Y X)) (Fin e) Complex)
    (K : Matrix (Fin e) (Prod X (Prod Y X)) Complex)
    (cap : u * e <= budget * (Fintype.card (Prod Y X) * Fintype.card X))
    (middle : 0 <= wireDist f w p q)
    (balance :
      (wireDist f w b p + wireDist f w d q + wireDist f w p q - wireDist f w b d) *
        Real.log (Fintype.card X) +
      (wireDist f w a p + wireDist f w c q + wireDist f w p q - wireDist f w a c) *
        Real.log (Fintype.card (Prod Y X)) <=
      wireDist f w p q * (Real.log u - Real.log budget)) :
    f (ofTensor (corners a b c d x y (H*K))) <= straightValue f a b c d x y := by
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
    have target := measured_straight f hf w a b c d x y
    have diff := mul_le_mul_of_nonneg_left
      (rank_saving (Fintype.card_pos_iff.mpr (Nonempty.intro (y,x)))
        (Fintype.card_pos_iff.mpr (Nonempty.intro x)) he hu hb cap) middle
    have first : ofTensor (corners a b c d x y (H*K)) <=
        ofTensor (correctionWires a b c d p q x y r) :=
      correction_restricts a b c d p q x y r H K
    refine (hf first).trans ?_
    apply NNReal.coe_le_coe.mp
    apply (Real.log_le_log_iff h.1 target.1).mp
    apply le_of_mul_le_mul_left _ hw
    rw [h.2, target.2]
    linarith only [diff, balance]

/-- A routing condition on distances alone. The external register
travels without a detour. The controller detour is measured relative
to the middle segment with message length M as the multiplier. -/
def shortRoute (w : Real) (a b c d p q : S) (M : Nat) : Prop :=
  0 <= wireDist f w p q /\
  wireDist f w b p + wireDist f w d q + wireDist f w p q <= wireDist f w b d /\
  (M : Real) * (wireDist f w a p + wireDist f w c q + wireDist f w p q - wireDist f w a c)
    <= 39 * wireDist f w p q

/-- A finite sufficient threshold on memory and relative allowance.
The same point is used at all six sites. -/
theorem correction_short (hf : Monotone f) {w : Real} (hw : 0 < w)
    (a b c d p q : S) (x : X) (y : Y) {u budget e M : Nat}
    (hu : 0 < u) (hb : 0 < budget) (hM : 0 < M)
    (route : shortRoute f w a b c d p q M)
    (memory : 39 * Real.log (Fintype.card (Prod Y X)) <=
      (M : Real) * (Real.log u - Real.log budget))
    (H : Matrix (Prod X (Prod Y X)) (Fin e) Complex)
    (K : Matrix (Fin e) (Prod X (Prod Y X)) Complex)
    (cap : u * e <= budget * (Fintype.card (Prod Y X) * Fintype.card X)) :
    f (ofTensor (corners a b c d x y (H*K))) <= straightValue f a b c d x y := by
  refine correction_le f hf hw a b c d p q x y hu hb H K cap route.1 ?_
  have nonneg (T : Type) [Fintype T] (z : T) : 0 <= Real.log (Fintype.card T) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (Nonempty.intro z)))
  have left := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr route.2.1) (nonneg X x)
  refine (add_le_of_nonpos_left left).trans ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hM : (0:Real) < M)
  have right := mul_le_mul_of_nonneg_right route.2.2 (nonneg (Prod Y X) (y,x))
  have paid := mul_le_mul_of_nonneg_left memory route.1
  linarith only [right, paid]

/-- Unit horizontal sides, two diagonal lower bounds, three equal
thirds along the external register and two upper bounds on the slants.
The squared bounds allow a height squared of 4/M + 4/M^2. -/
def thirdDistances (w : Real) (a b c d p q : S) (M : Nat) : Prop :=
  let n : Real := M
  wireDist f w a c = 1 /\ wireDist f w b d = 1 /\
  n + 2 <= n * wireDist f w b c /\ n + 2 <= n * wireDist f w a d /\
  wireDist f w b p = 1/3 /\ wireDist f w d q = 1/3 /\ wireDist f w p q = 1/3 /\
  9*n^2*(wireDist f w a p)^2 <= n^2 + 36*n + 36 /\
  9*n^2*(wireDist f w c q)^2 <= n^2 + 36*n + 36

private theorem one_slant {n x : Real} (hn : 12 <= n)
    (h : 9*n^2*x^2 <= n^2 + 36*n + 36) : n * (x - 1/3) <= 13/2 := by
  apply le_of_mul_le_mul_left _ (by linarith only [hn] : 0 < n)
  linarith only [sq_nonneg (n * (3*x-1)), h, hn]

/-- At these same six sites there is enough crossing excess for
the two-summand test and the controller detour is at most 13/M. -/
theorem thirds_bounds {w : Real} {a b c d p q : S} {M : Nat} (hm : 12 <= M)
    (h : thirdDistances f w a b c d p q M) :
    4 <= (wireDist f w b c + wireDist f w a d - (wireDist f w b d + wireDist f w a c)) *
      (M : Real) /\ shortRoute f w a b c d p q M := by
  have hn : (12:Real) <= M := by exact_mod_cast hm
  have e := h.2.2.2.2
  have l := one_slant hn e.2.2.2.1
  have r := one_slant hn e.2.2.2.2
  constructor
  next =>
    rw [h.1, h.2.1]
    linarith only [h.2.2.1, h.2.2.2.1]
  next =>
    unfold shortRoute
    rw [e.1, e.2.1, e.2.2.1, h.1, h.2.1]
    refine And.intro (by norm_num) (And.intro (by norm_num) ?_)
    linarith only [l, r]

end
end TensorGeometry.Classes
