/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.PriceComparison
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence

/-!
# Strict spectral comparison by a finite catalyst

The strict comparison assertion of Arithmetic tensor geometry,
Proposition 3.1. Adjoining the reverse inequality forces a finite
obstruction. Convert the common additive summand into a multiplicative
catalyst using the spare unit, without cancelling tensors in the
restriction order. This also gives a fixed exponential separation.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} {R : Type w} [Fintype S] [CommSemiring R] [Nonempty S]
    {X Y : Classes.{u, v, w} S R}

omit [Nonempty S] in
private theorem repeat_add {a b z : Classes.{u, v, w} S R} (h : a + z <= b + z) (n : Nat) :
    n * a + z <= n * b + z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have l := addMono ih (le_refl a)
    have t := addMono h (le_refl ((n : Classes.{u, v, w} S R) * b))
    rw [add_right_comm _ z, add_right_comm ((n : Classes.{u, v, w} S R) * b) z] at l
    rw [add_right_comm a z, add_right_comm b z,
      add_comm a ((n : Classes.{u, v, w} S R) * b),
      add_comm b ((n : Classes.{u, v, w} S R) * b)] at t
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact l.trans t

omit [Nonempty S] in
private theorem join {a b : Classes.{u, v, w} S R}
    (h : SemiringComparison.Combination {(Y, X)} a b) :
    Exists fun t => And (a = Y * t) (b = X * t) := by
  induction h with
  | zero =>
    refine Exists.intro 0 ?_
    simp
  | @step y x a b c e _ ih =>
    change (y, x) = (Y, X) at e
    cases e
    refine Exists.intro (c + ih.choose) ?_
    rw [mul_add, mul_add]
    exact And.intro (congrArg (fun x => Y * c + x) ih.choose_spec.1)
      (congrArg (fun x => X * c + x) ih.choose_spec.2)

private theorem obstruction
    (strict : forall f : RingHom (Classes.{u, v, w} S R) NNReal, Monotone f -> f X < f Y) :
    Exists fun t => Exists fun z => 1 + X * t + z <= Y * t + z := by
  let r : Set (Prod (Classes.{u, v, w} S R) (Classes.{u, v, w} S R)) :=
    fun p => p.1 <= p.2
  apply Classical.byContradiction
  intro neg
  have e := (SemiringComparison.exists_comparison_iff (r := r)
    (fun _ => le_rfl) (fun a b => le_trans a b) zero_le_class
    (fun a _ => addMono a le_rfl) (fun a _ => mulMono a le_rfl) exists_nat_ge
    {(Y, X)}).mpr (by
      intro a b z h bad
      have t := join h
      apply neg
      refine Exists.intro t.choose (Exists.intro z ?_)
      rw [<- t.choose_spec.1, <- t.choose_spec.2]
      exact bad)
  let f : RingHom (Classes.{u, v, w} S R) NNReal :=
    { toFun := fun a => NNReal.mk (e.choose a) (e.choose_spec.1 a)
      map_zero' := NNReal.eq (map_zero e.choose)
      map_one' := NNReal.eq (map_one e.choose)
      map_add' := fun a b => NNReal.eq (map_add e.choose a b)
      map_mul' := fun a b => NNReal.eq (map_mul e.choose a b) }
  have hf : Monotone f := fun _ _ p => NNReal.coe_le_coe.mp (e.choose_spec.2.1 _ _ p)
  exact (strict f hf).not_ge (NNReal.coe_le_coe.mp (e.choose_spec.2.2 Y X rfl))

private theorem absorb {u z : Classes.{u, v, w} S R} (hy : 1 <= Y)
    (h : 1 + X * u + z <= Y * u + z) :
    Exists fun t => And (1 <= t) (1 + X * t <= Y * t) := by
  let w := 1 + z
  let n := rank (1 + X * w)
  let c : Classes.{u, v, w} S R := n
  have large : 1 + X * w <= c := le_rank _
  have wz : z <= w := by
    simpa only [zero_add] using addMono (zero_le_class (1 : Classes.{u, v, w} S R)) (le_refl z)
  have ow : 1 <= w := by
    simpa only [add_zero] using addMono (le_refl (1 : Classes.{u, v, w} S R)) (zero_le_class z)
  refine Exists.intro (c * u + w) (And.intro ?_ ?_)
  case refine_1 =>
    simpa only [zero_add] using addMono (zero_le_class (c * u)) ow
  case refine_2 =>
    have zw : z <= Y * w := wz.trans ((one_mul w).symm.le.trans (mulMono hy le_rfl))
    calc
      1 + X * (c * u + w) = 1 + X * w + c * (X * u) := by rw [mul_add]; ac_rfl
      _ <= c + c * (X * u) := addMono large le_rfl
      _ = c * (1 + X * u) := by rw [mul_add, mul_one]
      _ <= c * (1 + X * u) + z := by
        simpa only [add_zero] using addMono (le_refl (c * (1 + X * u))) (zero_le_class z)
      _ <= c * (Y * u) + z := repeat_add h n
      _ <= c * (Y * u) + Y * w := addMono le_rfl zw
      _ = Y * (c * u + w) := by
        rw [mul_add Y (c * u) w]
        ac_rfl

/-- Strict inequality at every point is equivalent to one finite,
    reusable tensor comparison with a spare unit on the left. -/
theorem strict_iff_catalyst (hy : 1 <= Y) :
    (forall f : RingHom (Classes.{u, v, w} S R) NNReal, Monotone f -> f X < f Y) <->
      Exists fun t => And (1 <= t) (1 + X * t <= Y * t) := by
  constructor
  case mp =>
    intro h
    exact absorb hy (obstruction h).choose_spec.choose_spec
  case mpr =>
    intro e f hf
    have k := hf e.choose_spec.2
    rw [map_add, map_one, map_mul, map_mul] at k
    apply lt_of_not_ge
    intro bad
    have l := k.trans (mul_le_mul' bad le_rfl)
    exact (lt_add_of_pos_left _ zero_lt_one).not_ge l

omit [Nonempty S] in
private theorem catalyst_pow {t : Classes.{u, v, w} S R} (h : X * t <= Y * t)
    (n : Nat) : X ^ n * t <= Y ^ n * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      X ^ n * X * t = X ^ n * (X * t) := mul_assoc _ _ _
      _ <= X ^ n * (Y * t) := mulMono le_rfl h
      _ = Y * (X ^ n * t) := by ac_rfl
      _ <= Y * (Y ^ n * t) := mulMono le_rfl ih
      _ = Y ^ n * Y * t := by ac_rfl

private theorem eliminate_catalyst {t : Classes.{u, v, w} S R} (unit : 1 <= t)
    (h : X * t <= Y * t) (n : Nat) : X ^ n <= (rank t : Classes.{u, v, w} S R) * Y ^ n := by
  calc
    X ^ n = X ^ n * 1 := (mul_one _).symm
    _ <= X ^ n * t := mulMono le_rfl unit
    _ <= Y ^ n * t := catalyst_pow h _
    _ <= Y ^ n * (rank t : Classes.{u, v, w} S R) := mulMono le_rfl (le_rank _)
    _ = _ := mul_comm _ _

/-- A single natural multiplier works for every power. Only the right
    tensor needs to dominate the unit. -/
theorem spectral_comparison_of_one_le (hy : 1 <= Y)
    (h : forall f : RingHom (Classes.{u, v, w} S R) NNReal, Monotone f -> f X < f Y) :
    Exists fun C : Nat => forall n : Nat, X ^ n <= (C : Classes.{u, v, w} S R) * Y ^ n := by
  have e := (strict_iff_catalyst hy).mp h
  have k := addMono (zero_le_class (1 : Classes.{u, v, w} S R)) (le_refl (X * e.choose))
  rw [zero_add] at k
  exact Exists.intro (rank e.choose) (eliminate_catalyst e.choose_spec.1
    (k.trans e.choose_spec.2))

/-- Strict comparison in Proposition 3.1 over a field. The conclusion
    includes the zeroth power and does not require X to be nonzero. -/
theorem spectral_comparison {F : Type w} [Field F] {x y : Classes.{u, v, w} S F}
    (hy : Not (y = 0))
    (h : forall f : RingHom (Classes.{u, v, w} S F) NNReal, Monotone f -> f x < f y) :
    Exists fun C : Nat => forall n : Nat, x ^ n <= (C : Classes.{u, v, w} S F) * y ^ n :=
  spectral_comparison_of_one_le (one_le_of_ne_zero hy) h

/-- A strict comparison has an exponential margin. From a certificate t
    one can use k = rank (X * t) + 1 and pay rank t just once. -/
theorem spectral_comparison_scaled (hy : 1 <= Y)
    (h : forall f : RingHom (Classes.{u, v, w} S R) NNReal, Monotone f -> f X < f Y) :
    Exists fun k : Nat => And (0 < k) (Exists fun C : Nat => forall n : Nat,
      (((k : Classes.{u, v, w} S R) + 1) * X) ^ n <=
        (C : Classes.{u, v, w} S R) * ((k : Classes.{u, v, w} S R) * Y) ^ n) := by
  have e := (strict_iff_catalyst hy).mp h
  let t := e.choose
  let r := rank (X * t)
  let k : Classes.{u, v, w} S R := (r + 1 : Nat)
  have bound : X * t <= k := by
    refine (le_rank _).trans ?_
    rw [show k = (r : Classes.{u, v, w} S R) + 1 from Nat.cast_succ r]
    simpa only [add_zero] using addMono (le_refl (r : Classes.{u, v, w} S R))
      (zero_le_class (1 : Classes.{u, v, w} S R))
  refine Exists.intro (r + 1) (And.intro (Nat.succ_pos r) (Exists.intro (rank t) ?_))
  apply eliminate_catalyst e.choose_spec.1
  calc
    (k + 1) * X * t = X * t + k * (X * t) := by
      rw [mul_assoc, add_mul, one_mul, add_comm]
    _ <= k + k * (X * t) := addMono bound le_rfl
    _ = k * (1 + X * t) := by rw [mul_add, mul_one]
    _ <= k * (Y * t) := mulMono le_rfl e.choose_spec.2
    _ = k * Y * t := (mul_assoc _ _ _).symm

end TensorGeometry.Classes
