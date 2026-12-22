/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PowerPrice

/-!
# Spectral price of exchange on four endpoints

Read an operator at the two input and two output sites. Each site
has a coordinate for each of the three wires. Only unused coordinates
are fixed. The target operator supplies the equalities across the
diagonals and along the memory edge.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

open Matrix.Joint

variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]

open Classical in
/-- Only the sites outside the two endpoints must have the default symbol. -/
def idle (a b : S) (z : X) (x : S -> X) : Complex :=
  if forall s, Not (s = a) -> Not (s = b) -> x s = z then 1 else 0

theorem idle_match (a b : S) (z : X) (x : S -> X) :
    idle a b z x * (1 : Matrix X X Complex) (x a) (x b) =
      shared Complex (fun s => Or (s = a) (s = b)) z x := by
  classical
  rw [shared, pushDiagonal, Finset.sum_eq_single (x a)]
  next =>
    have iff' :
        (fun s => @ite X (Or (s = a) (s = b)) (Classical.propDecidable _) (x a) z) = x <->
          (forall s, Not (s = a) -> Not (s = b) -> x s = z) /\ x a = x b := by
      constructor
      next =>
        intro h
        constructor
        next =>
          intro s ha hb
          simpa [ha, hb] using (congrFun h s).symm
        next => simpa using congrFun h b
      next =>
        intro h
        funext s
        by_cases ha : s = a
        next => simp [ha]
        by_cases hb : s = b
        next => simpa [hb] using h.2
        simp [ha, hb, h.1 s ha hb]
    symm
    split
    next h =>
      have p := iff'.mp h
      rw [idle, ite_eq_left p.1, one_mul, Matrix.one_apply, ite_eq_left p.2]
    next h =>
      by_cases q : x a = x b
      next =>
        have no := fun hp => h (iff'.mpr (And.intro hp q))
        rw [idle, ite_eq_right no, zero_mul]
      next => simp [q]
  next =>
    intro j _ ne
    apply ite_eq_right
    intro h
    exact ne (by simpa using congrFun h a)
  next => simp

/-- At the external sites b and d, read the incoming and outgoing
messages. At the controller sites a and c, read the memory and the
opposite message coordinates. The masks enforce no message match. -/
def corners (a b c d : S) (x : X) (y : Y)
    (M : Matrix (Prod X (Prod Y X)) (Prod X (Prod Y X)) Complex) :
    Tensor Complex (fun _ : S => Prod X (Prod Y X)) :=
  displayEntry (fun z => ((z b).1,(z a).2.1,(z a).2.2))
    (fun z => ((z d).2.2,(z c).2.1,(z c).1))
    (fun z => idle b c x (fun s => (z s).1) * idle a c y (fun s => (z s).2.1) *
      idle a d x (fun s => (z s).2.2)) M

omit [Fintype X] [Fintype Y] in
theorem corners_add (a b c d : S) (x : X) (y : Y)
    (M N : Matrix (Prod X (Prod Y X)) (Prod X (Prod Y X)) Complex) :
    corners a b c d x y (M+N) = corners a b c d x y M + corners a b c d x y N := by
  funext z
  simp only [corners, displayEntry, Matrix.add_apply, mul_add, Pi.add_apply]

/-- The target class is exactly a product of three shared labels. -/
theorem corners_crossing (a b c d : S) (x : X) (y : Y) :
    ofTensor (corners a b c d x y (crossing X Y)) =
      ofTensor (shared Complex (fun s => Or (s = b) (s = c)) x) *
      (ofTensor (shared Complex (fun s => Or (s = a) (s = c)) y) *
        ofTensor (shared Complex (fun s => Or (s = a) (s = d)) x)) := by
  let A := shared Complex (fun s => Or (s = b) (s = c)) x
  let B := shared Complex (fun s => Or (s = a) (s = c)) y
  let D := shared Complex (fun s => Or (s = a) (s = d)) x
  change _ = ofTensor (tensor A (tensor B D))
  refine congrArg ofTensor ?_
  funext z
  simp only [corners, displayEntry, crossing, Matrix.of_apply, tensor, A, B, D, <- idle_match]
  ac_rfl

variable (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal)

omit [DecidableEq X] in
private theorem shared_pos (hf : Monotone f) (a b : S) (x : X) :
    0 < (f (ofTensor (shared Complex (fun s => Or (s = a) (s = b)) x)) : Real) := by
  have h := hf (one_le_shared Complex (fun s => Or (s = a) (s = b)) a (Or.inl rfl) x)
  rw [map_one] at h
  exact NNReal.coe_pos.mpr (zero_lt_one.trans_le h)

/-- The crossed message lengths and straight memory length are evaluated
at the same point and scale. The endpoints may coincide. -/
theorem crossing_price (hf : Monotone f) (w : Real) (a b c d : S) (x : X) (y : Y) :
    bitPrice f w (ofTensor (corners a b c d x y (crossing X Y))) =
      (wireDist f w b c + wireDist f w a d) * (Real.log (Fintype.card X) / Real.log 2) +
      wireDist f w a c * (Real.log (Fintype.card Y) / Real.log 2) := by
  rw [corners_crossing]
  have p := shared_pos f hf b c x
  have q := shared_pos f hf a c y
  have r := shared_pos f hf a d x
  have b1 := bitPrice_shared f hf w (fun s => Or (s = b) (s = c)) b (Or.inl rfl) x
  have b2 := bitPrice_shared f hf w (fun s => Or (s = a) (s = c)) a (Or.inl rfl) y
  have b3 := bitPrice_shared f hf w (fun s => Or (s = a) (s = d)) a (Or.inl rfl) x
  unfold wireDist
  rw [add_mul, <- b1, <- b2, <- b3]
  simp only [bitPrice, map_mul, NNReal.coe_mul, Real.log_mul p.ne' (mul_pos q r).ne',
    Real.log_mul q.ne' r.ne', mul_add]
  ac_rfl

/-- A shared cap on both summands costs at most one copy of the
scale. The logarithm is applied only to positive quantities. -/
theorem crossing_cap (hf : Monotone f) {w : Real} (hw : 0 <= w)
    (a b c d : S) (x : X) (y : Y) {C : NNReal} (hc : 0 < C)
    (h : f (ofTensor (corners a b c d x y (crossing X Y))) <= C + C) :
    (wireDist f w b c + wireDist f w a d) * (Real.log (Fintype.card X) / Real.log 2) +
      wireDist f w a c * (Real.log (Fintype.card Y) / Real.log 2) <=
      w + w / Real.log 2 * Real.log C := by
  have pos : 0 < (f (ofTensor (corners a b c d x y (crossing X Y))) : Real) := by
    rw [corners_crossing, map_mul, map_mul, NNReal.coe_mul, NNReal.coe_mul]
    exact mul_pos (shared_pos f hf b c x) (mul_pos (shared_pos f hf a c y) (shared_pos f hf a d x))
  have lg : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [<- crossing_price f hf w a b c d x y]
  unfold bitPrice
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log pos (NNReal.coe_le_coe.mpr h))
    (div_nonneg hw lg.le)).trans ?_
  rw [NNReal.coe_add, <- two_mul, Real.log_mul (by norm_num) (NNReal.coe_pos.mpr hc).ne',
    mul_add, div_mul_cancel_of_imp (fun e => (lg.ne' e).elim)]

variable {I : Type} [Fintype I] [DecidableEq I] {N : Nat} [NeZero N]

/-- An actual packed computation or its rank correction exceeds C.
Both summands use the same placement, point and common row count. -/
def expensive (I : Type) (N : Nat) [Fintype I] [DecidableEq I] [NeZero N]
    (y : Y) (a b c d : S) (u budget s h r : Nat) (C : NNReal) : Prop :=
  let D := I -> ZMod N
  let A := Prod Y D
  let n := Fintype.card A
  let m := Fintype.card D
  let value := fun M => f (ofTensor (corners a b c d (0 : D) y M))
  Exists fun Z : Type => Exists fun g : Fintype Z =>
    letI := g
    let l := Fintype.card Z
    Exists fun L : Matrix A (Prod Z (Fin r)) Complex =>
    Exists fun U : Matrix (Prod Z (Fin r)) A Complex =>
    Exists fun G : D -> D -> Matrix Z Z Complex =>
    Exists fun e : Nat =>
    Exists fun H : Matrix (Prod D A) (Fin e) Complex =>
    Exists fun K : Matrix (Fin e) (Prod D A) Complex =>
      n <= r*l /\ l < (h+1)*s /\ h*(r*l) < (h+1)*n /\
      u*e <= budget * (n*m) /\ L * U = 1 /\
      (C < value (wireProduct (wireStep L U G)) \/ C < value (H*K))

set_option maxHeartbeats 1200000 in
-- Keep the row count and all maps in the same dependent matrix factorization.
private theorem cheap_sum (hf : Monotone f) (y : Y) (a b c d : S)
    {u budget s h r : Nat} {C : NNReal}
    (no : Not (expensive f I N y a b c d u budget s h r C))
    (M) (hm : wireSum I N Y u budget s h r M) :
    f (ofTensor (corners a b c d (0 : I -> ZMod N) y M)) <= C+C := by
  refine Exists.elim hm fun Z hz => Exists.elim hz fun g hl => ?_
  let _ : Fintype Z := g
  refine Exists.elim hl fun L hu => Exists.elim hu fun U hg => ?_
  refine Exists.elim hg fun G he => Exists.elim he fun e hH => ?_
  refine Exists.elim hH fun H hK => Exists.elim hK fun K data => ?_
  let val := fun A => f (ofTensor (corners a b c d (0 : I -> ZMod N) y A))
  have both : Not (C < val (wireProduct (wireStep L U G)) \/ C < val (H*K)) := by
    intro bad
    apply no
    exact Exists.intro Z (Exists.intro g (Exists.intro L (Exists.intro U (Exists.intro G
      (Exists.intro e (Exists.intro H (Exists.intro K (And.intro data.1
        (And.intro data.2.1 (And.intro data.2.2.1 (And.intro data.2.2.2.1
          (And.intro data.2.2.2.2.1 bad))))))))))))
  rw [data.2.2.2.2.2, corners_add]
  exact (map_add_le f hf _ _).trans (add_le_add (le_of_not_gt (fun h => both (Or.inl h)))
    (le_of_not_gt (fun h => both (Or.inr h))))

/-- For every placement, point and nonnegative scale, each strict
threshold below the crossing price less one scale is exceeded by
one of the two actual networks. The point may depend on the format. -/
def exchangeTest (I : Type) (N : Nat) (Y : Type) [Fintype I] [DecidableEq I] [NeZero N]
    [Fintype Y] [DecidableEq Y] (u budget s : Nat) : Prop :=
  0 < s /\ forall h : Nat, 0 < h -> Exists fun r : Nat => 0 < r /\
    forall (S : Type) [Fintype S] (f : RingHom (Classes.{0, 0, 0} S Complex) NNReal),
    Monotone f -> forall (a b c d : S) (y : Y) (w : Real), 0 <= w ->
      forall C : NNReal, 0 < C ->
        w + w / Real.log 2 * Real.log C <
          (wireDist f w b c + wireDist f w a d) *
            (Real.log (Fintype.card (I -> ZMod N)) / Real.log 2) +
          wireDist f w a c * (Real.log (Fintype.card Y) / Real.log 2) ->
        expensive f I N y a b c d u budget s h r C

set_option maxHeartbeats 1200000 in
-- Interpolate the whole operator after the four site maps have been fixed.
theorem exchange_test {u budget s : Nat} (near : wireComparison I N Y u budget s) :
    exchangeTest I N Y u budget s := by
  refine And.intro near.1 ?_
  intro h hh
  refine Exists.elim (near.2 h hh) fun r hr => Exists.intro r (And.intro hr.1 ?_)
  intro S _ g hg a b c d y w hw C hc gap
  by_contra no
  apply gap.not_ge
  refine crossing_cap g hg hw a b c d (0 : I -> ZMod N) y hc ?_
  unfold corners
  exact power_price g hg a _ _ _ hr.2 (C := C+C) (cheap_sum g hg y a b c d no)

/-- The value of uncrossed transport at exactly the same point.
The two messages keep their sides and the controller keeps its memory. -/
def straightValue (a b c d : S) (x : X) (y : Y) : NNReal :=
  f (ofTensor (shared Complex (fun s => Or (s = b) (s = d)) x)) *
    (f (ofTensor (shared Complex (fun s => Or (s = a) (s = c)) y)) *
      f (ofTensor (shared Complex (fun s => Or (s = a) (s = c)) x)))

omit [DecidableEq X] [DecidableEq Y] in
theorem straight_price (hf : Monotone f) (w : Real) (a b c d : S) (x : X) (y : Y) :
    0 < (straightValue f a b c d x y : Real) /\
    w / Real.log 2 * Real.log (straightValue f a b c d x y) =
      (wireDist f w b d + wireDist f w a c) * (Real.log (Fintype.card X) / Real.log 2) +
      wireDist f w a c * (Real.log (Fintype.card Y) / Real.log 2) := by
  have p := shared_pos f hf b d x
  have q := shared_pos f hf a c y
  have r := shared_pos f hf a c x
  simp only [straightValue, NNReal.coe_mul]
  refine And.intro (mul_pos p (mul_pos q r)) ?_
  have b1 := bitPrice_shared f hf w (fun s => Or (s = b) (s = d)) b (Or.inl rfl) x
  have b2 := bitPrice_shared f hf w (fun s => Or (s = a) (s = c)) a (Or.inl rfl) y
  have b3 := bitPrice_shared f hf w (fun s => Or (s = a) (s = c)) a (Or.inl rfl) x
  unfold wireDist
  rw [add_mul, <- b1, <- b2, <- b3]
  simp only [bitPrice, Real.log_mul p.ne' (mul_pos q r).ne', Real.log_mul q.ne' r.ne', mul_add]
  ac_rfl

/-- Compare an arbitrary multiplicative excess over straight transport
against the excess length of the two message wires. Memory still counts
in the comparison value and the allowed rank of the correction. -/
def relativeTest (K : Type) (t : Nat) (Y : Type) [Fintype K] [DecidableEq K]
    [Fintype Y] [DecidableEq Y] (u budget s : Nat) : Prop :=
  0 < s /\ forall h : Nat, 0 < h -> Exists fun r : Nat => 0 < r /\
    forall (S : Type) [Fintype S] (g : RingHom (Classes.{0, 0, 0} S Complex) NNReal),
    Monotone g -> forall (a b c d : S) (y : Y) (w : Real), 0 <= w ->
      forall D : NNReal, 0 < D ->
        w + w / Real.log 2 * Real.log D <
          (wireDist g w b c + wireDist g w a d - (wireDist g w b d + wireDist g w a c)) *
            ((Fintype.card K : Real)^2 * t) ->
        expensive g (Prod K K) (2^t) y a b c d u budget s h r
          (D * straightValue g a b c d (0 : Prod K K -> ZMod (2^t)) y)

set_option maxHeartbeats 1400000 in
-- The two costs use the same message dimension, point and memory wire.
theorem relative_test {K : Type} [Fintype K] [DecidableEq K] {t u budget s : Nat}
    (h : exchangeTest (Prod K K) (2 ^ t) Y u budget s) : relativeTest K t Y u budget s := by
  refine And.intro h.1 ?_
  intro j hj
  refine Exists.elim (h.2 j hj) fun r hr => Exists.intro r (And.intro hr.1 ?_)
  intro S _ g hg a b c d y w hw D hd gap
  have mass := straight_price g hg w a b c d (0 : Prod K K -> ZMod (2^t)) y
  have size : Real.log (Fintype.card (Prod K K -> ZMod (2^t))) / Real.log 2 =
      (Fintype.card K : Real)^2 * t := by
    have nz : Not (Real.log 2 = 0) := (Real.log_pos one_lt_two).ne'
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow, Real.log_pow, Nat.cast_mul, <- mul_assoc,
      mul_div_assoc, div_self nz, mul_one, sq]
  refine hr.2 S g hg a b c d y w hw _ (mul_pos hd (NNReal.coe_pos.mp mass.1)) ?_
  rw [NNReal.coe_mul, Real.log_mul (NNReal.coe_pos.mpr hd).ne' mass.1.ne', mul_add, mass.2, size]
  linarith only [gap]

/-- A four-bit excess at scale at most three leaves room for a
factor of five fourths above straight transport, uniformly in memory. -/
def quarterTest (K : Type) (t : Nat) (Y : Type) [Fintype K] [DecidableEq K]
    [Fintype Y] [DecidableEq Y] (u budget s : Nat) : Prop :=
  forall h : Nat, 0 < h -> Exists fun r : Nat => 0 < r /\
    forall (S : Type) [Fintype S] (g : RingHom (Classes.{0, 0, 0} S Complex) NNReal),
    Monotone g -> forall (a b c d : S) (y : Y) (w : Real), 0 <= w -> w <= 3 ->
      4 <= (wireDist g w b c + wireDist g w a d - (wireDist g w b d + wireDist g w a c)) *
        ((Fintype.card K : Real)^2 * t) ->
      expensive g (Prod K K) (2^t) y a b c d u budget s h r
        (5/4 * straightValue g a b c d (0 : Prod K K -> ZMod (2^t)) y)

private theorem quarter_gap {w : Real} (hw : w <= 3) :
    w + w / Real.log 2 * Real.log ((5/4 : NNReal) : Real) < 4 := by
  have two : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hi := Real.log_lt_log (by norm_num : (0:Real) < (5/4)^3)
    (by norm_num : (5/4:Real)^3 < 2)
  rw [Real.log_pow] at hi
  norm_num at hi
  have eq : ((5/4 : NNReal) : Real) = 5/4 := by norm_num
  rw [eq]
  have low := Real.log_nonneg (by norm_num : (1:Real) <= 5/4)
  refine lt_of_le_of_lt (add_le_add hw (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hw two.le) low)) ?_
  apply lt_of_mul_lt_mul_right _ two.le
  rw [div_mul_eq_mul_div, add_mul, div_mul_cancel_of_imp (fun e => (two.ne' e).elim)]
  linarith only [hi]

theorem quarter_test {K : Type} [Fintype K] [DecidableEq K] {t u budget s : Nat}
    (h : relativeTest K t Y u budget s) : quarterTest K t Y u budget s := by
  intro j hj
  refine Exists.elim (h.2 j hj) fun r hr => Exists.intro r (And.intro hr.1 ?_)
  intro S _ g hg a b c d y w hw hi gap
  exact hr.2 S g hg a b c d y w hw (5/4) (by norm_num) ((quarter_gap hi).trans_le gap)

end
end TensorGeometry.Classes

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint TensorGeometry.Classes

variable {t : Nat} {K : Type} [Fintype K] [DecidableEq K]

/-- The spectral test on the full plane, conditional on the original
simultaneous approximation of the local scalar responses. -/
def spectralPrice (A : Fin (8 * t) -> ZMod (2 ^ t)) (budget : Nat) (K : Type)
    [Fintype K] [DecidableEq K] : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    let s := (Finset.univ.sum d) ^ Fintype.card (Cell t K)
    relativeTest K t (Cell t K -> Fin m) (t^10) budget s /\
      quarterTest K t (Cell t K -> Fin m) (t^10) budget s

theorem spectral_price {A : Fin (8 * t) -> ZMod (2 ^ t)} {budget : Nat}
    (h : wirePrice A budget K) : spectralPrice A budget K := by
  intro J _ d T S m r hm hr hT
  have sharp := relative_test (exchange_test (h J d T S m r hm hr hT))
  exact And.intro sharp (quarter_test sharp)

end
end FiniteChannel.Dyadic.Plane
