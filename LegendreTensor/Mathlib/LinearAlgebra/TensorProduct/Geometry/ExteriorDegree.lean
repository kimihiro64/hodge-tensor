/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorSplit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Optimal adjacent exterior levels

The two neighboring dimensions can be controlled simultaneously at
finite width with no rounding overhead. This module describes every
minimizer of the largest relative wire dimension.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Exterior

/-- The larger of the two wire ratios relative to targets r and 1/r.
    Only used for 0 < k < Q and r > 0. -/
def wireCost (Q k : Nat) (r : Real) : Real :=
  max (((Q.choose (k+1) : Real) / Q.choose k) / r)
    (((Q.choose (k-1) : Real) / Q.choose k) * r)

/-- The candidate degree at the right endpoint, clipped to Q-1. -/
def degree (Q : Nat) (r : Real) : Nat :=
  min (Q-1) (Nat.floor (((Q : Real) + 1) / (1+r)))

/-- The normalized cost uses the actual three level dimensions. -/
theorem wireCost_levels (J : Type*) [Fintype J] (k : Nat) (r : Real) :
    wireCost (Fintype.card J) k r =
      max (((Fintype.card (Level J (k+1)) : Real) / Fintype.card (Level J k)) / r)
        (((Fintype.card (Level J (k-1)) : Real) / Fintype.card (Level J k)) * r) := by
  simp only [wireCost, card_level]

variable {Q k : Nat} {r : Real}

private theorem choose_step (Q k : Nat) (hk : k <= Q) :
    (Q.choose (k+1) : Real) * (k+1) = (Q.choose k : Real) * (Q-k : Real) := by
  have h := congrArg (fun n : Nat => (n : Real)) (Nat.choose_succ_right_eq Q k)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using h

/-- Adjacent binomial ratios, with both denominators positive. -/
theorem wireCost_eq (lo : 1 <= k) (hi : k < Q) (r : Real) :
    wireCost Q k r = max (((Q : Real) - k) / ((k+1)*r))
      (((k : Real)*r) / (Q-k+1 : Real)) := by
  have b : 0 < (Q.choose k : Real) := Nat.cast_pos.mpr (Nat.choose_pos hi.le)
  have kp : 0 < (k : Real)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have gap : 0 < (Q : Real)-k+1 := add_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) zero_lt_one
  have up : (Q.choose (k+1) : Real) / Q.choose k = ((Q : Real)-k) / (k+1) := by
    apply (div_eq_div_iff b.ne' kp.ne').mpr
    rw [choose_step Q k hi.le, mul_comm]
  have down : (Q.choose (k-1) : Real) / Q.choose k = (k : Real) / (Q-k+1 : Real) := by
    apply (div_eq_div_iff b.ne' gap.ne').mpr
    have h := choose_step Q (k-1) ((Nat.sub_le _ _).trans hi.le)
    rw [Nat.sub_add_cancel lo, Nat.cast_sub lo, Nat.cast_one] at h
    rw [show (Q : Real)-k+1 = Q-(k-1 : Real) by linarith]
    rw [<- h, sub_add_cancel, mul_comm]
  rw [wireCost, up, down, div_div, div_mul_eq_mul_div]

/-- Both ratios meet their targets exactly on a closed interval of
    length one, intersected with the allowed integral degrees. -/
theorem wireCost_le_one (lo : 1 <= k) (hi : k < Q) (hr : 0 < r) :
    wireCost Q k r <= 1 <->
      And ((k : Real) * (1 + r) <= Q+1) ((Q : Real)+1 <= (k+1)*(1+r)) := by
  have kp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (zero_lt_one : (0 : Real) < 1)
  have gap : 0 < (Q : Real)-k+1 := add_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) zero_lt_one
  rw [wireCost_eq lo hi, max_le_iff, div_le_one (mul_pos kp hr), div_le_one gap]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

/-- A simultaneous strict saving is equivalent to lying in the open
    interval, so at most one degree can achieve it. -/
theorem wireCost_lt_one (lo : 1 <= k) (hi : k < Q) (hr : 0 < r) :
    wireCost Q k r < 1 <->
      And ((k : Real) * (1 + r) < Q+1) ((Q : Real)+1 < (k+1)*(1+r)) := by
  have kp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (zero_lt_one : (0 : Real) < 1)
  have gap : 0 < (Q : Real)-k+1 := add_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) zero_lt_one
  rw [wireCost_eq lo hi, max_lt_iff, div_lt_one (mul_pos kp hr), div_lt_one gap]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

/-- For the full transport range 1/Q <= r <= Q, the clipped floor is
    an interior degree and has no excess in either exterior dimension. -/
theorem degree_spec (hQ : 2 <= Q) (hr : 0 < r) (hmin : 1 <= Q*r) (hmax : r <= Q) :
    And (1 <= degree Q r) (And (degree Q r < Q) (wireCost Q (degree Q r) r <= 1)) := by
  let z := ((Q : Real)+1)/(1+r)
  have d : 0 < 1+r := add_pos zero_lt_one hr
  have low : 1 <= z := (one_le_div d).mpr (by linarith only [hmax])
  have fl : 1 <= Nat.floor z := by
    simpa only [Nat.floor_one] using Nat.floor_mono low
  have lo : 1 <= degree Q r := le_min (by omega) fl
  have hi : degree Q r < Q := (min_le_left _ _).trans_lt (by omega)
  refine And.intro lo (And.intro hi ((wireCost_le_one lo hi hr).mpr ?_))
  have eq : z * (1+r) = (Q : Real)+1 := ((div_eq_iff d.ne').mp rfl).symm
  constructor
  case left =>
    have k : degree Q r <= Nat.floor z := min_le_right _ _
    have u : (degree Q r : Real) <= z :=
      (Nat.cast_le.mpr k).trans (Nat.floor_le (zero_le_one.trans low))
    exact (mul_le_mul_of_nonneg_right u d.le).trans_eq eq
  case right =>
    rcases min_choice (Q-1) (Nat.floor z) with cap | floor
    case inl =>
      have u : degree Q r = Q-1 := cap
      rw [u, Nat.cast_sub (show 1 <= Q by omega), Nat.cast_one, sub_add_cancel]
      linarith only [hmin]
    case inr =>
      have u : degree Q r = Nat.floor z := floor
      rw [u, <- eq]
      exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one z).le d.le

private theorem at_most_one {l : Nat} (hr : 0 < r)
    (hk : And ((k : Real) * (1 + r) <= Q+1) ((Q : Real)+1 <= (k+1)*(1+r)))
    (hl : And ((l : Real) * (1 + r) < Q+1) ((Q : Real)+1 < (l+1)*(1+r))) : k = l := by
  have step (i j : Nat) (h : i < j) : ((i : Real)+1)*(1+r) <= j*(1+r) := by
    have e : ((i+1 : Nat) : Real) <= j := Nat.cast_le.mpr h
    rw [Nat.cast_add, Nat.cast_one] at e
    exact mul_le_mul_of_nonneg_right e (add_pos zero_lt_one hr).le
  rcases lt_trichotomy k l with a | b | c
  case inl => exact (hl.1.not_ge (hk.2.trans (step k l a))).elim
  case inr.inl => exact b
  case inr.inr => exact (hl.2.not_ge ((step l k c).trans hk.1)).elim

/-- Any degree meeting the two targets minimizes the larger relative
    cost. Every different degree costs at least one. -/
theorem competitor_ge_one (lo : 1 <= k) (hi : k < Q) (hr : 0 < r)
    (good : wireCost Q k r <= 1) {l : Nat} (ll : 1 <= l) (lh : l < Q) (ne : Not (k = l)) :
    1 <= wireCost Q l r := by
  apply le_of_not_gt
  exact fun h => ne (at_most_one hr ((wireCost_le_one lo hi hr).mp good)
    ((wireCost_lt_one ll lh hr).mp h))

/-- All minimizers, including ties, without any search over degrees. -/
theorem optimal_iff (hQ : 2 <= Q) (hr : 0 < r) (hmin : 1 <= Q*r) (hmax : r <= Q)
    (lo : 1 <= k) (hi : k < Q) :
    (forall l : Nat, 1 <= l -> l < Q -> wireCost Q k r <= wireCost Q l r) <->
      And ((k : Real) * (1 + r) <= Q+1) ((Q : Real)+1 <= (k+1)*(1+r)) := by
  rw [<- wireCost_le_one lo hi hr]
  constructor
  case mp =>
    intro best
    have h := degree_spec hQ hr hmin hmax
    exact (best _ h.1 h.2.1).trans h.2.2
  case mpr =>
    intro h l ll lh
    by_cases e : k = l
    case pos => rw [e]
    case neg => exact h.trans (competitor_ge_one lo hi hr h ll lh e)

/-- At the optimum, the only obstruction to beating both targets
    strictly is an integral value of (Q+1)/(1+r). -/
theorem degree_strict_iff (hQ : 2 <= Q) (hr : 0 < r) (hmin : 1 <= Q*r) (hmax : r <= Q) :
    wireCost Q (degree Q r) r < 1 <->
      Not (Exists fun n : Nat => (Q : Real) + 1 = n * (1 + r)) := by
  let d := degree Q r
  have v := degree_spec hQ hr hmin hmax
  have u := (wireCost_le_one v.1 v.2.1 hr).mp v.2.2
  rw [wireCost_lt_one v.1 v.2.1 hr]
  constructor
  case mp =>
    intro inside e
    have eq := e.choose_spec
    have h := (add_pos zero_lt_one hr).le
    by_cases k : e.choose <= d
    case pos =>
      have le : (e.choose : Real) <= degree Q r := Nat.cast_le.mpr k
      exact inside.1.not_ge (eq.le.trans (mul_le_mul_of_nonneg_right le h))
    case neg =>
      have le : ((degree Q r + 1 : Nat) : Real) <= e.choose :=
        Nat.cast_le.mpr (lt_of_not_ge k)
      rw [Nat.cast_add, Nat.cast_one] at le
      exact inside.2.not_ge ((mul_le_mul_of_nonneg_right le h).trans eq.ge)
  case mpr =>
    intro no
    refine And.intro (u.1.lt_of_ne ?_) (u.2.lt_of_ne ?_)
    case refine_1 => exact fun eq => no (Exists.intro d eq.symm)
    case refine_2 =>
      intro eq
      refine no (Exists.intro (degree Q r + 1) ?_)
      rw [Nat.cast_add, Nat.cast_one]
      exact eq

/-- The output of the rule bounds both actual ratios, without any
    asymptotic reserve. -/
theorem degree_ratios (hQ : 2 <= Q) (hr : 0 < r) (hmin : 1 <= Q*r) (hmax : r <= Q) :
    let d := degree Q r
    And ((Q.choose (d+1) : Real) / Q.choose d <= r)
      (((Q.choose (d-1) : Real) / Q.choose d) * r <= 1) := by
  have h := (degree_spec hQ hr hmin hmax).2.2
  rw [wireCost, max_le_iff, div_le_one hr] at h
  exact h

/-- Given the two original endpoint prices A and B, choose a degree
    controlling both logarithmic changes. D converts natural logs to
    the price units. For bit prices take D = distance / log 2. -/
theorem log_ratio_bounds (hQ : 2 <= Q) {A B D : Real} (hd : 0 < D)
    (transport : |A - B| <= D * Real.log Q) :
    let k := degree Q (Real.exp ((A - B) / D))
    And (1 <= k) (And (k < Q)
      (And (D * Real.log ((Q.choose (k+1) : Real) / Q.choose k) <= A - B)
        (D * Real.log ((Q.choose (k-1) : Real) / Q.choose k) <= B - A))) := by
  let z := (A - B) / D
  have eq : D * z = A - B := by
    rw [mul_comm]
    exact ((div_eq_iff hd.ne').mp rfl).symm
  have p : 0 < (Q : Real) := Nat.cast_pos.mpr (by omega)
  have up : Real.exp z <= Q := by
    have cmp : z <= Real.log Q := by
      apply le_of_not_gt
      intro bad
      have gap := mul_lt_mul_of_pos_left bad hd
      exact gap.not_ge (eq.le.trans ((le_abs_self _).trans transport))
    exact (Real.exp_le_exp.mpr cmp).trans_eq (Real.exp_log p)
  have lo : 1 <= (Q : Real) * Real.exp z := by
    have cmp : 0 <= Real.log Q + z := by
      apply le_of_not_gt
      intro bad
      have neg := (abs_le.mp transport).1
      have gap := mul_lt_mul_of_pos_left bad hd
      rw [mul_zero, mul_add, eq] at gap
      linarith only [gap, neg]
    have e := Real.exp_le_exp.mpr cmp
    rw [Real.exp_zero, Real.exp_add, Real.exp_log p] at e
    exact e
  have v := degree_spec hQ (Real.exp_pos z) lo up
  have h := degree_ratios hQ (Real.exp_pos z) lo up
  let k := degree Q (Real.exp z)
  have hk : k < Q := v.2.1
  have good (l : Nat) (hl : l <= Q) : 0 < (Q.choose l : Real) / Q.choose k :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hl)) (Nat.cast_pos.mpr (Nat.choose_pos hk.le))
  refine And.intro v.1 (And.intro v.2.1 (And.intro ?_ ?_))
  case refine_1 =>
    have b := Real.log_le_log (good (k+1) hk) h.1
    rw [Real.log_exp] at b
    exact (mul_le_mul_of_nonneg_left b hd.le).trans_eq eq
  case refine_2 =>
    have t := good (k-1) (by omega)
    have b := Real.log_le_log (mul_pos t (Real.exp_pos z)) h.2
    rw [Real.log_mul t.ne' (Real.exp_pos z).ne', Real.log_exp, Real.log_one] at b
    have m := mul_le_mul_of_nonneg_left b hd.le
    rw [mul_zero, mul_add, eq] at m
    linarith only [m]

/-- The transport interval is also necessary for two-sided feasibility
    among the interior degrees. -/
theorem exists_degree_iff (hQ : 2 <= Q) (hr : 0 < r) :
    (Exists fun k : Nat => And (1 <= k) (And (k < Q) (wireCost Q k r <= 1))) <->
      And (1 <= Q*r) (r <= Q) := by
  constructor
  case mp =>
    intro e
    have b := e.choose_spec
    have h := (wireCost_le_one b.1 b.2.1 hr).mp b.2.2
    have low : ((1 : Nat) : Real) <= e.choose := Nat.cast_le.mpr b.1
    have high : ((e.choose + 1 : Nat) : Real) <= Q := Nat.cast_le.mpr b.2.1
    rw [Nat.cast_one] at low
    rw [Nat.cast_add, Nat.cast_one] at high
    have d := (add_pos zero_lt_one hr).le
    have bot := (mul_le_mul_of_nonneg_right low d).trans h.1
    have top := h.2.trans (mul_le_mul_of_nonneg_right high d)
    constructor <;> linarith only [bot, top]
  case mpr =>
    intro h
    exact Exists.intro _ (degree_spec hQ hr h.1 h.2)

/-- One finite choice works for *every* interpolation fraction. The two
    branches here are already net of the common auxiliary wire. The cost
    of summing them remains separate. -/
theorem balanced_routes (hQ : 2 <= Q) {A B D : Real} (hd : 0 < D)
    (transport : |A - B| <= D * Real.log Q) :
    let k := degree Q (Real.exp ((A - B) / D))
    And (1 <= k) (And (k < Q) (forall t : Real, 0 <= t -> t <= 1 ->
      max (B + (1-t) * D * Real.log ((Q.choose (k+1) : Real) / Q.choose k))
        (A + t * D * Real.log ((Q.choose (k-1) : Real) / Q.choose k)) <=
          (1-t)*A + t*B)) := by
  have e := log_ratio_bounds hQ hd transport
  refine And.intro e.1 (And.intro e.2.1 ?_)
  intro t lo hi
  have l := mul_le_mul_of_nonneg_left e.2.2.1 (sub_nonneg.mpr hi)
  have r := mul_le_mul_of_nonneg_left e.2.2.2 lo
  refine max_le ?_ ?_
  case refine_1 => linarith only [l]
  case refine_2 => linarith only [r]

end TensorGeometry.Exterior

end
