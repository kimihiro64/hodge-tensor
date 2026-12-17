/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.EndpointCoupling

/-!
# Optimal coupling of two binary endpoint decisions

Simultaneous movement can use a single bit. For a wire with arbitrary
endpoint fractions the joint bound has just one variable. The mixed
difference of the four endpoint prices chooses the optimal extreme.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t

/-- Expected price when the two one-marginals are s and t, and
    w is the probability of choosing one in both coordinates. -/
def couplingCost (s t w c00 c01 c10 c11 : Real) : Real :=
  (1-s-t+w)*c00 + (t-w)*c01 + (s-w)*c10 + w*c11

/-- The two extremes of the feasible interval coincide when one
    of the choices is deterministic. Either is optimal at zero slope. -/
def optimalWeight (s t c00 c01 c10 c11 : Real) : Real :=
  if c00 + c11 <= c01 + c10 then min s t else max 0 (s+t-1)

/-- Exactly the nonnegative probability tables with these marginals. -/
theorem coupling_bounds (s t w : Real) :
    And (max 0 (s+t-1) <= w) (w <= min s t) <->
      And (0 <= 1-s-t+w) (And (0 <= t-w) (And (0 <= s-w) (0 <= w))) := by
  rw [max_le_iff, le_min_iff]
  constructor
  case mp =>
    intro h
    exact And.intro (by linarith only [h.1.2])
      (And.intro (sub_nonneg.mpr h.2.2) (And.intro (sub_nonneg.mpr h.2.1) h.1.1))
  case mpr =>
    intro h
    exact And.intro (And.intro h.2.2.2 (by linarith only [h.1]))
      (And.intro (sub_nonneg.mp h.2.2.1) (sub_nonneg.mp h.2.1))

/-- One feasible choice attains the minimum over the entire interval. -/
theorem coupling_optimal {s t : Real} (hs : 0 <= s) (hs' : s <= 1)
    (ht : 0 <= t) (ht' : t <= 1) (c00 c01 c10 c11 : Real) :
    let w := optimalWeight s t c00 c01 c10 c11
    And (And (max 0 (s+t-1) <= w) (w <= min s t))
      (forall u : Real, max 0 (s+t-1) <= u -> u <= min s t ->
        couplingCost s t w c00 c01 c10 c11 <= couplingCost s t u c00 c01 c10 c11) := by
  have ok : max 0 (s+t-1) <= min s t := by
    exact max_le (le_min hs ht) (le_min (by linarith only [ht']) (by linarith only [hs']))
  dsimp only [optimalWeight]
  split
  case isTrue h =>
    refine And.intro (And.intro ok le_rfl) ?_
    intro u _ hu
    have e := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
    unfold couplingCost
    linarith only [e]
  case isFalse h =>
    refine And.intro (And.intro le_rfl ok) ?_
    intro u hu _
    have e := mul_nonneg (sub_nonneg.mpr (lt_of_not_ge h).le) (sub_nonneg.mpr hu)
    unfold couplingCost
    linarith only [e]

variable {S : Type u} {F : Type w} [Fintype S] [Field F] [Nonempty S]

/-- Different segments traversed at one common fraction can use the
    same endpoint bit, even when the tensor has more than two indices. -/
theorem synchronous_convexity {I : Type t} [Fintype I]
    (f : RingHom (Classes.{u, max v t, w} S F) NNReal) (hf : Monotone f)
    {a : Real} (ha : 0 <= a) {A : I -> Type v} [forall i, Fintype (A i)]
    (T : Tensor F A) (nz : Not (T = 0)) (x r z : I -> S)
    {s : Real} (hs : 0 <= s) (ht : s <= 1)
    (dx : forall i, wireDist f a (z i) (x i) = (1-s) * wireDist f a (x i) (r i))
    (dr : forall i, wireDist f a (z i) (r i) = s * wireDist f a (x i) (r i)) :
    bitPrice f a (atSites T z) <=
      (1 - s) * bitPrice f a (atSites T r) + s * bitPrice f a (atSites T x) := by
  let m := fun b : Bool => if b then s else 1-s
  have pos (b : Bool) : 0 <= m b := by
    cases b with
    | false => exact sub_nonneg.mpr ht
    | true => exact hs
  have one : Finset.univ.sum m = 1 := by simp [m]
  have h := joint_convexity m f hf ha pos one T nz x r z (fun _ => id) (fun _ => s)
    (fun _ => hs) (fun _ => ht) (fun _ => by simp [endpointMean, m]) dx dr
  simpa [endpointMean, m, Fintype.sum_bool, add_comm] using h

variable (f : RingHom (Classes.{u, v, w} S F) NNReal)

omit [Nonempty S] in
private theorem binary_price (hf : Monotone f) (a : Real) (p : Bool -> S) :
    bitPrice f a (atSites (diagonal Bool F (ULift.{v} (Fin 2))) p) =
      wireDist f a (p false) (p true) := by
  have h := diagonal_move_price f hf a (p false) (p true) binaryZero.{v}
  have single : Set.range (fun _ : Bool => p false) = (fun s => s = p false) := by
    funext s
    exact propext (Iff.intro (fun h => h.choose_spec.symm) (fun e => Exists.intro true e.symm))
  have eq : (fun i => cond i (p true) (p false)) = p := by funext i; cases i <;> rfl
  have two := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  rw [eq, atSites_diagonal F (fun _ => p false) binaryZero.{v}, single, shared_single,
    Fintype.card_ulift, Fintype.card_fin, Nat.cast_ofNat, div_self two.ne', mul_one] at h
  simpa only [bitPrice, map_one, NNReal.coe_one, Real.log_one, mul_zero, sub_zero] using h

omit [Nonempty S] in
private theorem binary_nonzero (F : Type w) [Field F] :
    Not (diagonal Bool F (ULift.{v} (Fin 2)) = 0) := by
  intro bad
  have h := congrFun bad (fun _ => binaryZero.{v})
  classical
  rw [diagonal, Finset.sum_eq_single binaryZero.{v} (fun j _ ne => by
    apply ite_eq_right
    intro e
    exact ne (congrFun e true)) (by simp), ite_eq_left rfl] at h
  exact one_ne_zero h

/-- A site at a prescribed fraction, with the fraction measured from
    the first endpoint. This predicate makes no assertion of existence. -/
def AtFraction (a : Real) (r x z : S) (s : Real) : Prop :=
  And (wireDist f a z x = (1-s) * wireDist f a x r)
    (wireDist f a z r = s * wireDist f a x r)

/-- The common coin gives convexity of wire distance on any two
    segments at an equal fraction. -/
theorem distance_convex (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {s : Real} (hs : 0 <= s) (ht : s <= 1)
    {p q r x z y : S} (hz : AtFraction f a p q z s) (hy : AtFraction f a r x y s) :
    wireDist f a z y <= (1 - s) * wireDist f a p r + s * wireDist f a q x := by
  have h := synchronous_convexity f hf ha _ (binary_nonzero.{v, w} F)
    (fun i => cond i x q) (fun i => cond i r p) (fun i => cond i y z)
    hs ht (fun i => by cases i <;> first | exact hz.1 | exact hy.1)
    (fun i => by cases i <;> first | exact hz.2 | exact hy.2)
  rw [binary_price f hf, binary_price f hf, binary_price f hf] at h
  exact h

/-- A point at a given fraction is unique up to distance zero. -/
theorem interval_unique (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {s : Real} (hs : 0 <= s) (ht : s <= 1)
    {p q z y : S} (hz : AtFraction f a p q z s) (hy : AtFraction f a p q y s) :
    wireDist f a z y = 0 := by
  have h := distance_convex f hf ha hs ht hz hy
  have self (x) : wireDist f a x x = 0 := (wirePseudoMetric f hf ha).dist_self _
  rw [self, self, mul_zero, mul_zero, add_zero] at h
  exact le_antisymm h (labelPrice_bounds f hf ha
    (fun j => Or (j = z) (j = y)) z (Or.inl rfl)).1

/-- The four-cell price bound for arbitrary, even unequal, fractions. -/
theorem coupled_distance (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {s t w : Real} (hs : 0 <= s) (hs' : s <= 1) (ht : 0 <= t) (ht' : t <= 1)
    {p q r x z y : S} (hz : AtFraction f a p q z s) (hy : AtFraction f a r x y t)
    (lo : max 0 (s+t-1) <= w) (hi : w <= min s t) :
    wireDist f a z y <= couplingCost s t w (wireDist f a p r) (wireDist f a p x)
      (wireDist f a q r) (wireDist f a q x) := by
  let m := fun u : Prod Bool Bool =>
    cond u.1 (cond u.2 w (s-w)) (cond u.2 (t-w) (1-s-t+w))
  let coin := fun (i : Bool) (u : Prod Bool Bool) => cond i u.2 u.1
  have weights := (coupling_bounds s t w).mp (And.intro lo hi)
  have pos (u : Prod Bool Bool) : 0 <= m u := by
    cases u with
    | mk i j =>
      cases i <;> cases j
      all_goals first | exact weights.1 | exact weights.2.1 | exact weights.2.2.1
                      | exact weights.2.2.2
  have one : Finset.univ.sum m = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    linarith
  have mass (i : Bool) :
      endpointMean m (fun u => if coin i u then 1 else 0) = cond i t s := by
    rw [endpointMean, Fintype.sum_prod_type]
    cases i <;> simp [coin, m]
  have h := joint_convexity m f hf ha pos one _ (binary_nonzero.{v, w} F)
    (fun i => cond i x q) (fun i => cond i r p) (fun i => cond i y z)
    coin (fun i => cond i t s)
    (fun i => by cases i <;> first | exact hs | exact ht)
    (fun i => by cases i <;> first | exact hs' | exact ht') mass
    (fun i => by cases i <;> first | exact hz.1 | exact hy.1)
    (fun i => by cases i <;> first | exact hz.2 | exact hy.2)
  rw [binary_price f hf, endpointMean, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool, binary_price f hf, m, coin, Bool.cond_true, Bool.cond_false,
    Bool.false_eq_true, ite_true, ite_false] at h
  unfold couplingCost
  linarith only [h]

/-- A computable best upper bound among all couplings with the given
    two marginals. The actual distance may be smaller. -/
theorem distance_optimal (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {s t : Real} (hs : 0 <= s) (hs' : s <= 1) (ht : 0 <= t) (ht' : t <= 1)
    {p q r x z y : S} (hz : AtFraction f a p q z s) (hy : AtFraction f a r x y t) :
    let d := wireDist f a
    let w := optimalWeight s t (d p r) (d p x) (d q r) (d q x)
    let cost := fun u => couplingCost s t u (d p r) (d p x) (d q r) (d q x)
    And (d z y <= cost w) (forall u, max 0 (s+t-1) <= u -> u <= min s t -> cost w <= cost u) := by
  intro d w cost
  have h := coupling_optimal hs hs' ht ht' (d p r) (d p x) (d q r) (d q x)
  exact And.intro (coupled_distance f hf ha hs hs' ht ht' hz hy h.1.1 h.1.2) h.2

/-- The upper bound is attained on a common segment, even for
    different fractions. No intermediate point is constructed here. -/
theorem fraction_distance (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {s t : Real} (hs : 0 <= s) (hs' : s <= 1) (ht : 0 <= t) (ht' : t <= 1)
    {p q z y : S} (hz : AtFraction f a p q z s) (hy : AtFraction f a p q y t) :
    wireDist f a z y = |s - t| * wireDist f a p q := by
  have low : max 0 (s+t-1) <= min s t :=
    max_le (le_min hs ht) (le_min (by linarith only [ht']) (by linarith only [hs']))
  have upper := coupled_distance f hf ha hs hs' ht ht' hz hy low le_rfl
  have self (x) : wireDist f a x x = 0 := (wirePseudoMetric f hf ha).dist_self _
  have sym (x y) : wireDist f a x y = wireDist f a y x :=
    (wirePseudoMetric f hf ha).dist_comm _ _
  rw [couplingCost, self, self, sym q p, mul_zero, mul_zero] at upper
  have left := wireDist_triangle f hf ha z y p
  have right := wireDist_triangle f hf ha y z p
  rw [sym y z] at right
  have zs := hz.2
  have yt := hy.2
  rw [sym q p] at zs yt
  rcases le_total s t with l | r
  case inl =>
    rw [min_eq_left l] at upper
    rw [abs_of_nonpos (sub_nonpos.mpr l)]
    linarith only [upper, right, zs, yt]
  case inr =>
    rw [min_eq_right r] at upper
    rw [abs_of_nonneg (sub_nonneg.mpr r)]
    linarith only [upper, left, zs, yt]

/-- The exact excess of the independent endpoint price on a common
    segment. It vanishes when either choice is deterministic. -/
theorem independent_excess (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {s t : Real} (hs : 0 <= s) (hs' : s <= 1) (ht : 0 <= t) (ht' : t <= 1)
    {p q z y : S} (hz : AtFraction f a p q z s) (hy : AtFraction f a p q y t) :
    let d := wireDist f a
    couplingCost s t (s*t) (d p p) (d p q) (d q p) (d q q) - d z y =
      2 * (min s t - s*t) * d p q := by
  have self (x) : wireDist f a x x = 0 := (wirePseudoMetric f hf ha).dist_self _
  have sym : wireDist f a q p = wireDist f a p q := (wirePseudoMetric f hf ha).dist_comm _ _
  dsimp only
  rw [couplingCost, fraction_distance f hf ha hs hs' ht ht' hz hy, self, self, sym]
  rcases le_total s t with l | r
  case inl =>
    rw [min_eq_left l, abs_of_nonpos (sub_nonpos.mpr l)]
    linarith
  case inr =>
    rw [min_eq_right r, abs_of_nonneg (sub_nonneg.mpr r)]
    linarith

/-- The saving is strict at all interior fractions of a segment
    with positive endpoint distance. -/
theorem wire_gain (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {s t : Real} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    {p q z y : S} (hz : AtFraction f a p q z s) (hy : AtFraction f a p q y t)
    (hd : 0 < wireDist f a p q) :
    let d := wireDist f a
    d z y < couplingCost s t (s*t) (d p p) (d p q) (d q p) (d q q) := by
  dsimp only
  apply sub_pos.mp
  rw [independent_excess f hf ha hs.le hs'.le ht.le ht'.le hz hy]
  have lo : s*t < min s t := lt_min
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht' hs)
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hs' ht)
  exact mul_pos (mul_pos (by linarith) (sub_pos.mpr lo)) hd

end TensorGeometry.Classes

end
