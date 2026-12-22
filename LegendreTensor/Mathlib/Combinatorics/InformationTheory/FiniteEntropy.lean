/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss of information when adding a finite random variable

A bounded observer of a sum can distinguish a translate by the
difference of two independent draws only at a cost in entropy.
The observer may vary with previously received messages.
-/

set_option autoImplicit false

namespace FiniteChannel
noncomputable section

/-- A probability vector on a finite type. -/
structure Law (I : Type) [Fintype I] where
  /-- Probability assigned to each outcome. -/
  mass : I -> Real
  nonneg : forall i, 0 <= mass i
  total : Finset.univ.sum mass = 1

namespace Law

variable {I J : Type} [Fintype I] [Fintype J]

/-- Average of a real observable. -/
def avg (p : Law I) (f : I -> Real) : Real :=
  Finset.univ.sum fun i => p.mass i * f i

theorem mass_le (p : Law I) (i : I) : p.mass i <= 1 :=
  (Finset.single_le_sum (fun j _ => p.nonneg j) (Finset.mem_univ i)).trans_eq p.total

theorem on_support (p : Law I) {f g : I -> Real}
    (h : forall i, 0 < p.mass i -> f i <= g i) : p.avg f <= p.avg g := by
  apply Finset.sum_le_sum
  intro i _
  rcases (p.nonneg i).eq_or_lt with e | a
  next =>
    simp [<- e]
  next =>
    exact mul_le_mul_of_nonneg_left (h i a) a.le

theorem mono (p : Law I) {f g : I -> Real}
    (h : forall i, f i <= g i) : p.avg f <= p.avg g :=
  p.on_support fun i _ => h i

theorem avg_const (p : Law I) (r : Real) : p.avg (fun _ => r) = r := by
  rw [avg, <- Finset.sum_mul, p.total, one_mul]

theorem avg_sub (p : Law I) (f g : I -> Real) :
    p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (p : Law I) (r : Real) (f : I -> Real) :
    p.avg (fun i => r * f i) = r * p.avg f := by
  simp only [avg, Finset.mul_sum, mul_left_comm r]

theorem exchange (p : Law I) (q : Law J) (f : I -> J -> Real) :
    p.avg (fun i => q.avg (f i)) = q.avg (fun j => p.avg (fun i => f i j)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (p.mass _)]

/-- Independent sampling. -/
def prod (p : Law I) (q : Law J) : Law (Prod I J) where
  mass ij := p.mass ij.1 * q.mass ij.2
  nonneg ij := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp only [Fintype.sum_prod_type, <- Finset.mul_sum, q.total, mul_one, p.total]

theorem prod_avg (p : Law I) (q : Law J) (f : Prod I J -> Real) :
    (p.prod q).avg f = p.avg (fun i => q.avg (fun j => f (i, j))) := by
  simp only [avg, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- A known input. -/
def point (i : I) [DecidableEq I] : Law I where
  mass j := if j = i then 1 else 0
  nonneg j := by split <;> norm_num
  total := by simp

theorem point_avg [DecidableEq I] (i : I) (f : I -> Real) :
    (point i).avg f = f i := by simp [avg, point]

/-- The uniform law on a nonempty finite type. -/
def uniform (I : Type) [Fintype I] [Nonempty I] : Law I where
  mass _ := 1 / (Fintype.card I : Real)
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

/-- Negative Shannon entropy in natural units, with the zero term set to zero. -/
def negEnt (p : Law I) : Real := p.avg (fun i => Real.log (p.mass i))

theorem negEnt_nonpos (p : Law I) : p.negEnt <= 0 :=
  (p.mono (g := fun _ => 0) (fun i =>
    Real.log_nonpos (p.nonneg i) (p.mass_le i))).trans_eq (p.avg_const 0)

private theorem tangent {p q : Real} (hp : 0 <= p) (hq : 0 <= q)
    (hs : 0 < p -> 0 < q) :
    p - q <= p * Real.log p - p * Real.log q := by
  rcases hp.eq_or_lt with e | a
  next =>
    simp [<- e, hq]
  next =>
    have b := hs a
    have h := Real.log_le_sub_one_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h hp
    rw [sub_mul, sub_mul, show q / p * p = q by field_simp] at h'
    linarith

theorem negEnt_lower [Nonempty I] (p : Law I) :
    -Real.log (Fintype.card I) <= p.negEnt := by
  have hp : 0 < (Fintype.card I : Real) := Nat.cast_pos.mpr Fintype.card_pos
  let q := uniform I
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    tangent (p.nonneg i) (q.nonneg i) (fun _ => by unfold q uniform; dsimp; positivity)
  rw [Finset.sum_sub_distrib, p.total, q.total, Finset.sum_sub_distrib] at h
  change 1 - 1 <= p.negEnt - p.avg (fun i => Real.log (q.mass i)) at h
  simp only [q, uniform, one_div, Real.log_inv, avg_const] at h
  linarith

private theorem tilt {p q r f : Real} (hp : 0 <= p) (hq : 0 <= q)
    (hs : 0 < p -> 0 < q) (hr : 0 <= r) (hf : 0 <= f) (hf' : f <= 1) :
    r * (p * f - q * f) <=
      (p * Real.log p - p * Real.log q) - (p - q) + p * r^2 := by
  have a := mul_nonneg hr hf
  have b : 0 < 1 + r*f := by linarith
  have j := Real.log_le_sub_one_of_pos (inv_pos.mpr b)
  rw [Real.log_inv] at j
  have k := mul_le_mul_of_nonneg_right j b.le
  rw [sub_mul, <- one_div, show 1 / (1+r*f) * (1+r*f) = 1 by field_simp] at k
  have m : r*f - r^2 <= Real.log (1+r*f) := by
    apply le_of_mul_le_mul_right _ b
    have v : (r*f)^2 <= r^2 := by nlinarith [mul_self_le_mul_self a (mul_le_of_le_one_right hr hf')]
    nlinarith only [v, mul_nonneg (sq_nonneg r) a, k]
  rcases hp.eq_or_lt with e | u
  next =>
    rw [<- e]
    nlinarith [mul_nonneg hq a]
  next =>
    have h := tangent hp (mul_nonneg hq b.le) (fun _ => mul_pos (hs u) b)
    rw [Real.log_mul (hs u).ne' b.ne'] at h
    linarith only [h, mul_le_mul_of_nonneg_left m hp]

theorem distinguish (p q : Law I)
    (hs : forall i, 0 < p.mass i -> 0 < q.mass i)
    (f : I -> Real) (hf : forall i, 0 <= f i /\ f i <= 1)
    (r : Real) (hr : 0 <= r) :
    r * (p.avg f - q.avg f) <=
      p.negEnt - p.avg (fun i => Real.log (q.mass i)) + r^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    tilt (p.nonneg i) (q.nonneg i) (hs i) hr (hf i).1 (hf i).2
  simp only [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.sum_mul,
    Finset.sum_sub_distrib, p.total, q.total, sub_self, sub_zero, one_mul] at h
  exact h

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- The law of a sum of independent draws. -/
def conv (p v : Law G) : Law G where
  mass b := v.avg (fun x => p.mass (b - x))
  nonneg b := (v.avg_const 0).ge.trans (v.mono fun x => p.nonneg (b - x))
  total := by
    unfold avg
    rw [Finset.sum_comm]
    have h (x : G) : Finset.univ.sum (fun b => p.mass (b-x)) = 1 :=
      (Fintype.sum_equiv (Equiv.subRight x) _ p.mass (fun _ => rfl)).trans p.total
    simp only [<- Finset.mul_sum, h, mul_one, v.total]

theorem conv_avg (p v : Law G) (f : G -> Real) :
    (p.conv v).avg f = v.avg (fun x => p.avg (fun a => f (a+x))) := by
  simp only [conv, avg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.addRight x)
  intro a
  simp [mul_assoc]

private theorem translated (p v : Law G) (x : G) (hx : 0 < v.mass x)
    (f : G -> Real) (hf : forall i, 0 <= f i /\ f i <= 1)
    (r : Real) (hr : 0 <= r) :
    r * (p.avg f - v.avg (fun z => p.avg (fun a => f (a + (z-x))))) <=
      p.negEnt - p.avg (fun a => Real.log ((p.conv v).mass (a+x))) + r^2 := by
  classical
  let s := p.conv (point x)
  have e (b : G) : s.mass b = p.mass (b-x) := point_avg _ _
  have pos (b : G) (hb : 0 < s.mass b) : 0 < (p.conv v).mass b := by
    rw [e] at hb
    exact (mul_pos hx hb).trans_le (Finset.single_le_sum
      (f := fun z => v.mass z * p.mass (b-z))
      (fun z _ => mul_nonneg (v.nonneg z) (p.nonneg _)) (Finset.mem_univ x))
  have h := distinguish s (p.conv v) pos (fun b => f (b-x)) (fun b => hf _) r hr
  simp only [negEnt, e] at h
  simp only [s, conv_avg, point_avg, add_sub_cancel_right] at h
  simp only [add_sub_assoc] at h
  exact h

/-- An independent draw from the incoming law replaces the true addend.
The resulting score loss is controlled by the entropy gain of convolution. -/
theorem mix_loss (p v : Law G) (f : G -> Real) (hf : forall i, 0 <= f i /\ f i <= 1)
    (r : Real) (hr : 0 <= r) :
    r * (p.avg f - v.avg (fun x => v.avg (fun z => p.avg (fun a => f (a + (z-x)))))) <=
      p.negEnt - (p.conv v).negEnt + r^2 := by
  have h := v.on_support (fun x hx => translated p v x hx f hf r hr)
  have add (g : G -> Real) (c : Real) :
      v.avg (fun x => g x + c) = v.avg g + c := by
    simp only [avg, mul_add, Finset.sum_add_distrib, <- Finset.sum_mul, v.total, one_mul]
  rw [avg_mul, avg_sub, avg_const, add, avg_sub, avg_const] at h
  rw [<- conv_avg p v (fun b => Real.log ((p.conv v).mass b))] at h
  exact h

end Law
end
end FiniteChannel
