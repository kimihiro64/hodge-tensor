/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorDegree

/-!
# The sum charge for the two exterior routes

Both adjacent ratios may improve strictly. The sum of their relative
masses nevertheless exceeds one. This limitation concerns the two
separate budgets, without a bound for cancellation between their arrays.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Exterior

/-- Upper dimension ratio relative to target r. -/
def upFactor (Q k : Nat) (r : Real) : Real :=
  ((Q.choose (k+1) : Real) / Q.choose k) / r

/-- Lower dimension ratio relative to target 1/r. -/
def downFactor (Q k : Nat) (r : Real) : Real :=
  ((Q.choose (k-1) : Real) / Q.choose k) * r

/-- The relative sum at exponents x and y, after factoring out the
    desired interpolation value. -/
def pairMass (p m x y : Real) : Real :=
  Real.exp (x * Real.log p) + Real.exp (y * Real.log m)

/-- For distance fraction c and interpolation parameter t, the two
    exponents are (1-t)c and tc. -/
def charge (Q k : Nat) (r c t : Real) : Real :=
  pairMass (upFactor Q k r) (downFactor Q k r) ((1-t)*c) (t*c)

variable {Q k : Nat} {r c t : Real}

private theorem denominators (lo : 1 <= k) (hi : k < Q) :
    And (1 <= (k : Real)) (1 <= (Q : Real) - k) := by
  have hk : ((1 : Nat) : Real) <= k := Nat.cast_le.mpr lo
  have hq : ((k+1 : Nat) : Real) <= Q := Nat.cast_le.mpr hi
  rw [Nat.cast_add, Nat.cast_one] at hq
  rw [Nat.cast_one] at hk
  exact And.intro hk (by linarith only [hq])

/-- Closed forms with no binomial coefficients in the denominators. -/
theorem factors_eq (lo : 1 <= k) (hi : k < Q) :
    And (upFactor Q k r = ((Q : Real)-k) / ((k+1)*r))
      (downFactor Q k r = ((k : Real)*r) / (Q-k+1 : Real)) := by
  have step (n : Nat) (hn : n <= Q) :
      (Q.choose (n+1) : Real) * (n+1) = (Q.choose n : Real) * (Q-n : Real) := by
    have h := congrArg (fun m : Nat => (m : Real)) (Nat.choose_succ_right_eq Q n)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn] using h
  have b : 0 < (Q.choose k : Real) := Nat.cast_pos.mpr (Nat.choose_pos hi.le)
  have h := denominators lo hi
  constructor
  case left =>
    rw [upFactor, <- div_div]
    apply congrArg (fun z => z / r)
    have kp : 0 < (k : Real)+1 := by linarith only [h.1]
    apply (div_eq_div_iff b.ne' kp.ne').mpr
    rw [step k hi.le, mul_comm]
  case right =>
    rw [downFactor, <- div_mul_eq_mul_div]
    apply congrArg (fun z => z * r)
    have gap : 0 < (Q : Real)-k+1 := by linarith only [h.2]
    apply (div_eq_div_iff b.ne' gap.ne').mpr
    have d := step (k-1) ((Nat.sub_le _ _).trans hi.le)
    rw [Nat.sub_add_cancel lo, Nat.cast_sub lo, Nat.cast_one] at d
    rw [show (Q : Real)-k+1 = Q-(k-1 : Real) by linarith, <- d, sub_add_cancel, mul_comm]

private theorem positive (lo : 1 <= k) (hi : k < Q) (hr : 0 < r) :
    And (0 < upFactor Q k r) (0 < downFactor Q k r) := by
  have a := zero_lt_one.trans_le (denominators lo hi).1
  have b := zero_lt_one.trans_le (denominators lo hi).2
  rw [(factors_eq lo hi).1, (factors_eq lo hi).2]
  exact And.intro (div_pos b (mul_pos (add_pos a zero_lt_one) hr))
    (div_pos (mul_pos a hr) (add_pos b zero_lt_one))

/-- The target ratio cancels from the product of the two factors. -/
theorem factor_product (lo : 1 <= k) (hi : k < Q) (hr : 0 < r) :
    upFactor Q k r * downFactor Q k r =
      ((k : Real)*(Q-k)) / ((k+1)*(Q-k+1) : Real) := by
  have h := denominators lo hi
  have b : 0 < ((k+1)*(Q-k+1) : Real) :=
    mul_pos (by linarith only [h.1]) (by linarith only [h.2])
  rw [(factors_eq lo hi).1, (factors_eq lo hi).2, div_mul_div_comm]
  have d : 0 < ((k+1)*r*(Q-k+1) : Real) :=
    mul_pos (mul_pos (by linarith only [h.1]) hr) (by linarith only [h.2])
  apply (div_eq_div_iff d.ne' b.ne').mpr
  ac_rfl

/-- Sharp lower bound for the residual product at fixed Q. -/
theorem product_floor (lo : 1 <= k) (hi : k < Q) (hr : 0 < r) :
    ((Q : Real)-1) / (2*Q) <= upFactor Q k r * downFactor Q k r := by
  have h := denominators lo hi
  have d : 0 < ((k+1)*(Q-k+1) : Real) :=
    mul_pos (by linarith only [h.1]) (by linarith only [h.2])
  have z : 0 < 2*(Q : Real) := by linarith only [h.1, h.2]
  have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2))
    (show 0 <= (Q : Real)+1 by linarith only [h.1, h.2])
  rw [factor_product lo hi hr]
  apply le_of_mul_le_mul_right _ d
  rw [div_mul_eq_mul_div]
  have cancel (x y : Real) (hy : 0 < y) : x / y * y = x :=
    ((div_eq_iff hy.ne').mp rfl).symm
  rw [cancel _ _ d]
  apply le_of_mul_le_mul_right _ z
  rw [cancel _ _ z]
  linarith only [e]

private theorem quarter (lo : 1 <= k) (hi : k < Q) :
    (1 : Real)/4 <= ((Q : Real)-1)/(2*Q) := by
  have h := denominators lo hi
  have z : 0 < 2*(Q : Real) := by linarith only [h.1, h.2]
  apply le_of_mul_le_mul_right _ z
  have e : ((Q : Real)-1) / (2*Q) * (2*Q) = (Q : Real)-1 := ((div_eq_iff z.ne').mp rfl).symm
  rw [e]
  linarith only [h.1, h.2]

private theorem tangent {p x : Real} (hp : 0 < p) (hx : x <= 1) :
    p + (1-x)*p*(1-p) <= Real.exp (x * Real.log p) := by
  have z := Real.add_one_le_exp ((x-1) * Real.log p)
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (sub_nonneg.mpr hx)
  have t : 1 + (1-x)*(1-p) <= Real.exp ((x-1)*Real.log p) := by linarith only [z, b]
  have u := mul_le_mul_of_nonneg_left t hp.le
  have eq : p * Real.exp ((x-1)*Real.log p) = Real.exp (x*Real.log p) := by
    calc
      _ = Real.exp (Real.log p) * Real.exp ((x-1)*Real.log p) := by rw [Real.exp_log hp]
      _ = _ := by
        rw [<- Real.exp_add]
        congr 1
        linarith
  rw [eq] at u
  linarith only [u]

/-- If both factors are at most one, the common cost of the two terms
    exceeds one by at least their product. This uses the joint condition
    on the exponents and on the product, not separate worst cases. -/
theorem pairMass_lower {p m x y : Real} (hp : 0 < p) (hm : 0 < m)
    (lp : p <= 1) (lm : m <= 1) (prod : (1 : Real)/4 <= p*m)
    (hx : 0 <= x) (hy : 0 <= y) (total : x+y <= 1) :
    1 + p*m <= pairMass p m x y := by
  have add : 1 <= p+m := by
    apply le_of_not_gt
    intro bad
    have sq := mul_self_lt_mul_self (add_pos hp hm).le bad
    linarith only [sq, prod, sq_nonneg (p-m)]
  have L := tangent hp (show x <= 1 by linarith only [hy, total])
  have M := tangent hm (show y <= 1 by linarith only [hx, total])
  have a := mul_nonneg (mul_nonneg (show 0 <= 1-x by linarith only [hy, total])
    (sub_nonneg.mpr lp)) (sub_nonneg.mpr add)
  have b := mul_nonneg (mul_nonneg (show 0 <= 1-y by linarith only [hx, total])
    (sub_nonneg.mpr lm)) (sub_nonneg.mpr add)
  have c := mul_nonneg (sub_nonneg.mpr total)
    (mul_nonneg (sub_nonneg.mpr lp) (sub_nonneg.mpr lm))
  unfold pairMass
  linarith only [L, M, a, b, c]

/-- Sharp floor for the charged sum over all degrees that meet both
    targets. The exponents sum to the distance fraction c. -/
theorem charge_lower (lo : 1 <= k) (hi : k < Q) (hr : 0 < r)
    (good : wireCost Q k r <= 1) (hc : 0 <= c) (hc' : c <= 1)
    (ht : 0 <= t) (ht' : t <= 1) :
    1 + ((Q : Real)-1)/(2*Q) <= charge Q k r c t := by
  have b := product_floor lo hi hr
  have p := positive lo hi hr
  have g : And (upFactor Q k r <= 1) (downFactor Q k r <= 1) := max_le_iff.mp good
  exact (add_le_add le_rfl b).trans (pairMass_lower p.1 p.2 g.1 g.2
    ((quarter lo hi).trans b) (mul_nonneg (sub_nonneg.mpr ht') hc) (mul_nonneg ht hc)
    (by linarith only [hc']))

private theorem mass_ge_one {p x : Real} (hp : 1 <= p) (hx : 0 <= x) :
    1 <= Real.exp (x * Real.log p) :=
  Real.one_le_exp (mul_nonneg hx (Real.log_nonneg hp))

/-- Even without the ratio feasibility requirement, the two separate
    price bounds can never pay for adding the two branches in full. -/
theorem charge_gt_one (lo : 1 <= k) (hi : k < Q) (hr : 0 < r)
    (hc : 0 <= c) (hc' : c <= 1) (ht : 0 <= t) (ht' : t <= 1) :
    1 < charge Q k r c t := by
  by_cases h : wireCost Q k r <= 1
  case pos =>
    have p := quarter lo hi
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by linarith only [p]))
      (charge_lower lo hi hr h hc hc' ht ht')
  case neg =>
    change Not (max (upFactor Q k r) (downFactor Q k r) <= 1) at h
    rcases lt_max_iff.mp (lt_of_not_ge h) with a | b
    case inl =>
      exact lt_of_le_of_lt (mass_ge_one a.le (mul_nonneg (sub_nonneg.mpr ht') hc))
        (lt_add_of_pos_right _ (Real.exp_pos _))
    case inr =>
      exact lt_of_le_of_lt (mass_ge_one b.le (mul_nonneg ht hc))
        (lt_add_of_pos_left _ (Real.exp_pos _))

/-- The uniform excess is attained by a saturated target and an
    endpoint placement. This tests the budget, not equality on a tensor. -/
theorem charge_attained (hQ : 2 <= Q) :
    And (wireCost Q 1 Q <= 1) (charge Q 1 Q 1 0 = 1 + ((Q : Real)-1)/(2*Q)) := by
  have hi : 1 < Q := hQ
  have p : 0 < (Q : Real) := Nat.cast_pos.mpr (by omega)
  have e := factors_eq (r := (Q : Real)) le_rfl hi
  have u : upFactor Q 1 Q = ((Q : Real)-1)/(2*Q) := by
    rw [e.1, Nat.cast_one, one_add_one_eq_two]
  have pp := (positive (r := (Q : Real)) le_rfl hi p).1
  constructor
  case left =>
    apply (wireCost_le_one le_rfl hi p).mpr
    rw [Nat.cast_one]
    constructor <;> linarith only [p]
  case right =>
    rw [charge, pairMass, sub_zero, zero_mul, zero_mul, Real.exp_zero, one_mul, one_mul,
      Real.exp_log pp, u, add_comm]

/-- Each feasible choice is between the sharp floor and two. -/
theorem charge_window (lo : 1 <= k) (hi : k < Q) (hr : 0 < r)
    (good : wireCost Q k r <= 1) (hc : 0 <= c) (hc' : c <= 1)
    (ht : 0 <= t) (ht' : t <= 1) :
    And (1 + ((Q : Real)-1)/(2*Q) <= charge Q k r c t) (charge Q k r c t <= 2) := by
  have p := positive lo hi hr
  have g : And (upFactor Q k r <= 1) (downFactor Q k r <= 1) := max_le_iff.mp good
  refine And.intro (charge_lower lo hi hr good hc hc' ht ht') ?_
  have u := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr ht') hc) (Real.log_nonpos p.1.le g.1))
  have l := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg ht hc) (Real.log_nonpos p.2.le g.2))
  exact (add_le_add u l).trans_eq one_add_one_eq_two

/-- The mass of the two net branch estimates divided by the mass of
    the interpolation target. D is the distance per natural log unit
    and S is the output scale in the same units. -/
def relativeMass (Q k : Nat) (A B D S t : Real) : Real :=
  let target := (1-t)*A + t*B
  let u := B + (1-t)*D*Real.log ((Q.choose (k+1) : Real) / Q.choose k)
  let l := A + t*D*Real.log ((Q.choose (k-1) : Real) / Q.choose k)
  Real.exp ((u-target)/S) + Real.exp ((l-target)/S)

/-- Cancel the target before estimating either route. -/
theorem relativeMass_eq (lo : 1 <= k) (hi : k < Q) (A B D S t : Real) (hd : 0 < D) :
    relativeMass Q k A B D S t =
      charge Q k (Real.exp ((A-B)/D)) (D/S) t := by
  have good (l : Nat) (hl : l <= Q) : 0 < (Q.choose l : Real) / Q.choose k :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hl)) (Nat.cast_pos.mpr (Nat.choose_pos hi.le))
  have e : (A-B)/D*D = A-B := ((div_eq_iff hd.ne').mp rfl).symm
  have r := (Real.exp_pos ((A-B)/D)).ne'
  simp only [relativeMass, charge, pairMass, upFactor, downFactor, Real.log_div
    (good _ hi).ne' r, Real.log_mul (good (k-1) (by omega)).ne' r, Real.log_exp]
  congr 2
  all_goals
    rw [<- mul_div_assoc, div_mul_eq_mul_div]
    congr 1
    linarith only [e, congrArg (fun x => t*x) e]

/-- For any valid degree, summing the two displayed price budgets is
    strictly more expensive than the target, even at a strict ratio gain. -/
theorem relativeMass_gt_one (lo : 1 <= k) (hi : k < Q) (A B : Real)
    {D S : Real} (hd : 0 < D) (scale : D <= S) (ht : 0 <= t) (ht' : t <= 1) :
    1 < relativeMass Q k A B D S t := by
  have hs := hd.trans_le scale
  rw [relativeMass_eq lo hi A B D S t hd]
  exact charge_gt_one lo hi (Real.exp_pos _) (div_pos hd hs).le ((div_le_one hs).mpr scale)
    ht ht'

/-- At the exact degree selected for interpolation the relative sum
    never exceeds two and has a sharp, width-dependent excess above one. -/
theorem relativeMass_window (hQ : 2 <= Q) {A B D S : Real} (hd : 0 < D)
    (transport : |A-B| <= D * Real.log Q) (scale : D <= S)
    (ht : 0 <= t) (ht' : t <= 1) :
    let k := degree Q (Real.exp ((A-B)/D))
    And (1 + ((Q : Real)-1)/(2*Q) <= relativeMass Q k A B D S t)
      (relativeMass Q k A B D S t <= 2) := by
  let r := Real.exp ((A-B)/D)
  let k := degree Q r
  have hr : 0 < r := Real.exp_pos _
  have b := log_ratio_bounds hQ hd transport
  have lo : 1 <= k := b.1
  have hi : k < Q := b.2.1
  have p := positive lo hi hr
  have e : D * ((A-B)/D) = A-B := by
    rw [mul_comm]
    exact ((div_eq_iff hd.ne').mp rfl).symm
  have good : wireCost Q k r <= 1 := by
    refine max_le_iff.mpr (And.intro ?_ ?_)
    case refine_1 =>
      rw [div_le_one hr]
      apply (Real.log_le_log_iff (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hi))
        (Nat.cast_pos.mpr (Nat.choose_pos hi.le))) hr).mp
      apply le_of_mul_le_mul_left _ hd
      rw [show Real.log r = (A-B)/D from Real.log_exp _, e]
      exact b.2.2.1
    case refine_2 =>
      apply (Real.log_le_log_iff p.2 zero_lt_one).mp
      apply le_of_mul_le_mul_left _ hd
      have a : 0 < (Q.choose (k-1) : Real) / Q.choose k :=
        div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
          (Nat.cast_pos.mpr (Nat.choose_pos hi.le))
      rw [downFactor, Real.log_mul a.ne' hr.ne', mul_add,
        show Real.log r = (A-B)/D from Real.log_exp _, e, Real.log_one, mul_zero]
      have z : D * Real.log ((Q.choose (k-1) : Real) / Q.choose k) <= B-A := b.2.2.2
      linarith only [z]
  have hs := hd.trans_le scale
  intro j
  rw [relativeMass_eq lo hi A B D S t hd]
  exact charge_window lo hi hr good (div_pos hd hs).le ((div_le_one hs).mpr scale) ht ht'

end TensorGeometry.Exterior

end
