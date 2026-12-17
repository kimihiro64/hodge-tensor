/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacedComparison
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Restricting a spectral point to an occupied set

The value of the binary diagonal detects the two possibilities. In the
positive case a unique positive power restores the semiring laws, even
for placements with repeated sites. In the other case every nonzero
class has value one.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t

section Scalar

variable {A : Type*} [CommSemiring A]

private theorem close_all_scales (x y : Real) (h : forall n : Nat, n * x <= n * y + 2) :
    x <= y := by
  apply le_of_not_gt
  intro lt
  have a := Archimedean.arch 3 (sub_pos.mpr lt)
  have b := a.choose_spec
  rw [nsmul_eq_mul] at b
  linarith only [b, h a.choose]

/-- A multiplicative evaluation that fixes natural scalars and preserves joint
    comparisons under addition is automatically additive. -/
theorem add_of_nat_comparison (g : MonoidWithZeroHom A NNReal)
    (nat : forall n : Nat, g n = n)
    (comp : forall a b c d, g a <= g c -> g b <= g d -> g (a + b) <= g (c + d))
    (x y : A) : g (x + y) = g x + g y := by
  have bounds (n : Nat) :
      And ((n : Real) * g (x + y) <= (n : Real) * (g x + g y : NNReal) + 2)
        ((n : Real) * (g x + g y : NNReal) <= (n : Real) * g (x + y) + 2) := by
    let k := fun a => Nat.floor (g ((n : A) * a) : Real)
    have lo (a : A) : g (k a) <= g ((n : A) * a) := by
      rw [nat, <- NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.floor_le (NNReal.coe_nonneg _)
    have hi (a : A) : g ((n : A) * a) <= g ((k a + 1 : Nat) : A) := by
      rw [nat, <- NNReal.coe_le_coe, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    have low := comp _ _ _ _ (lo x) (lo y)
    have high := comp _ _ _ _ (hi x) (hi y)
    rw [<- Nat.cast_add, nat, <- mul_add, map_mul, nat] at low high
    have lx := lo x
    have ly := lo y
    have hx := hi x
    have hy := hi y
    simp only [map_mul, nat] at lx ly hx hy
    simp only [<- NNReal.coe_le_coe, NNReal.coe_natCast, NNReal.coe_mul]
      at lx ly hx hy low high
    simp only [Nat.cast_add, Nat.cast_one] at hx hy low high
    rw [NNReal.coe_add, mul_add]
    constructor
    case left => linarith only [lx, ly, high]
    case right => linarith only [hx, hy, low]
  apply NNReal.eq
  exact le_antisymm (close_all_scales _ _ (fun n => (bounds n).1))
    (close_all_scales _ _ (fun n => (bounds n).2))

end Scalar

namespace Classes

variable {S : Type u} {I : Type t} {F : Type w} [Fintype S] [Fintype I] [Field F]
    (f : RingHom (Classes.{u, max v t, w} S F) NNReal) (x : I -> S)

variable [Nonempty I]

/-- The binary diagonal determines all positive scalar values at this placement. -/
theorem placedValue_log_nat (hf : Monotone f) (n : Nat) (hn : 0 < n) :
    Real.log (placedValue.{u, v, w, t} f x n : Real) * Real.log 2 =
      Real.log n * Real.log (placedValue.{u, v, w, t} f x 2 : Real) := by
  let i := Classical.arbitrary I
  have e := log_shared_ratio f hf (Set.range x) (x i) (Exists.intro i rfl)
    (ULift.up.{t} (ULift.up.{v} (Fin.mk 0 hn)))
    (ULift.up.{t} (ULift.up.{v} (Fin.mk 0 (show 0 < 2 from Nat.zero_lt_two))))
  rw [placedValue_nat f x n hn, <- Nat.cast_two (R := Classes.{t, v, w} I F),
    placedValue_nat f x 2 Nat.zero_lt_two]
  simpa only [Fintype.card_ulift, Fintype.card_fin, Nat.cast_two] using e

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by linarith)

private theorem scalar_lower (hf : Monotone f) (n : Nat) (hn : 0 < n) :
    1 <= placedValue.{u, v, w, t} f x n := by
  let i := Classical.arbitrary I
  rw [placedValue_nat f x n hn]
  simpa only [map_one] using hf (one_le_shared F (Set.range x) (x i) (Exists.intro i rfl)
    (ULift.up.{t} (ULift.up.{v} (Fin.mk 0 hn))))

/-- Even a completely collapsed placement keeps the unit value. -/
theorem one_le_placed_two (hf : Monotone f) : 1 <= placedValue.{u, v, w, t} f x 2 := by
  simpa only [Nat.cast_two] using scalar_lower f x hf 2 Nat.zero_lt_two

/-- Binary value one forces all nonzero values to collapse to one.
    The proof uses the full rank bound, with no fixed alphabet cutoff. -/
theorem placedValue_eq_one (hf : Monotone f) (h : placedValue.{u, v, w, t} f x 2 = 1)
    {a : Classes.{t, v, w} I F} (ha : Not (a = 0)) : placedValue f x a = 1 := by
  have mon : Monotone (placedValue.{u, v, w, t} f x) :=
    fun _ _ hab => hf (regroup_mono x hab)
  have lo := mon (one_le_of_ne_zero ha)
  rw [map_one] at lo
  refine le_antisymm ((mon (le_rank a)).trans ?_) lo
  generalize rank a = n
  rcases Nat.eq_zero_or_pos n with e | hn
  case inl => rw [e, Nat.cast_zero, map_zero]; exact zero_le_one
  case inr =>
    have r := placedValue_log_nat.{u, v, w, t} f x hf n hn
    rw [h, NNReal.coe_one, Real.log_one, mul_zero] at r
    have z := (mul_eq_zero.mp r).resolve_right log_two_pos.ne'
    have p := NNReal.coe_pos.mpr (zero_lt_one.trans_le (scalar_lower.{u, v, w, t} f x hf n hn))
    rw [<- NNReal.coe_le_coe, NNReal.coe_one, <- Real.exp_log p, z, Real.exp_zero]

omit [Nonempty I] in
private def powered (r : Real) (hr : 0 < r) :
    MonoidWithZeroHom (Classes.{t, v, w} I F) NNReal where
  toFun a := placedValue f x a ^ r
  map_zero' := by rw [map_zero, NNReal.zero_rpow hr.ne']
  map_one' := by rw [map_one, NNReal.one_rpow]
  map_mul' a b := by rw [map_mul, NNReal.mul_rpow]

private theorem powered_nat (hf : Monotone f) (r : Real) (hr : 0 < r)
    (scale : r * Real.log (placedValue.{u, v, w, t} f x 2 : Real) = Real.log 2) (n : Nat) :
    powered.{u, v, w, t} f x r hr n = n := by
  rcases Nat.eq_zero_or_pos n with e | hn
  case inl => rw [e, Nat.cast_zero, Nat.cast_zero, map_zero]
  case inr =>
    change placedValue.{u, v, w, t} f x n ^ r = (n : NNReal)
    apply NNReal.eq
    rw [NNReal.coe_rpow, NNReal.coe_natCast]
    have p := NNReal.coe_pos.mpr (zero_lt_one.trans_le (scalar_lower.{u, v, w, t} f x hf n hn))
    have pn : 0 < (n : Real) := Nat.cast_pos.mpr hn
    apply Real.log_injOn_pos (Real.rpow_pos_of_pos p r) pn
    rw [Real.log_rpow p]
    have eq := placedValue_log_nat.{u, v, w, t} f x hf n hn
    have c := congrArg (fun z => r * z) eq
    change r * (_ * _) = r * (_ * _) at c
    rw [<- mul_assoc, mul_left_comm r (Real.log n), scale] at c
    exact (mul_eq_mul_right_iff.mp c).resolve_right log_two_pos.ne'

private theorem powered_comp (hf : Monotone f) (r : Real) (hr : 0 < r) :
    let g := powered.{u, v, w, t} f x r hr
    forall a b c d, g a <= g c -> g b <= g d -> g (a + b) <= g (c + d) := by
  intro g a b c d ha hb
  have cmp (a b : Classes.{t, v, w} I F) :
      g a <= g b <-> placedValue f x a <= placedValue f x b :=
    NNReal.rpow_le_rpow_iff hr
  have ca := (cmp _ _).mp ha
  have cb := (cmp _ _).mp hb
  apply (cmp _ _).mpr
  have inc (a b : Classes.{t, v, w} I F) :
      placedValue f x a <= placedValue f x (a + b) := by
    apply hf
    apply regroup_mono
    simpa only [add_zero] using addMono (le_refl a) (zero_le_class b)
  have sub (a b : Classes.{t, v, w} I F) :
      placedValue f x (a + b) <= placedValue f x a + placedValue f x b := by
    change f (regroup x (a + b)) <= f (regroup x a) + f (regroup x b)
    rw [<- map_add]
    exact hf (regroup_add_le x a b)
  simpa only [one_mul] using compare_add (placedValue f x) inc sub
    (M := 1) (b := c) (d := d) (x := a) (y := b)
    (by rw [one_mul]; exact ca) (by rw [one_mul]; exact cb)

omit [Nonempty I] in
private theorem log_pos_of_binary (h : 1 < placedValue.{u, v, w, t} f x 2) :
    0 < Real.log (placedValue.{u, v, w, t} f x 2 : Real) :=
  Real.log_pos (by simpa only [NNReal.coe_one] using NNReal.coe_lt_coe.mpr h)

/-- Raising the grouped values to a positive power defines a spectral point
    exactly at the scale imposed by the binary diagonal. -/
theorem placed_power_iff (hf : Monotone f) (r : Real) (hr : 0 < r) :
    (Exists fun g : RingHom (Classes.{t, v, w} I F) NNReal =>
      And (Monotone g) (forall a, g a = placedValue f x a ^ r)) <->
    And (1 < placedValue.{u, v, w, t} f x 2)
      (r = Real.log 2 / Real.log (placedValue.{u, v, w, t} f x 2 : Real)) := by
  constructor
  case mp =>
    intro e
    have eq := e.choose_spec.2 2
    rw [map_ofNat] at eq
    have pos : 1 < placedValue.{u, v, w, t} f x 2 := by
      refine (one_le_placed_two f x hf).lt_of_ne ?_
      intro bad
      rw [<- bad, NNReal.one_rpow] at eq
      exact (one_lt_two : (1 : NNReal) < 2).ne eq.symm
    refine And.intro pos ((eq_div_iff (log_pos_of_binary f x pos).ne').mpr ?_)
    have h := congrArg (fun z : NNReal => Real.log (z : Real)) eq
    have hp := NNReal.coe_pos.mpr (zero_lt_one.trans pos)
    simpa only [NNReal.coe_ofNat, NNReal.coe_rpow, Real.log_rpow hp] using h.symm
  case mpr =>
    intro h
    let g := powered.{u, v, w, t} f x r hr
    have law : forall a b, g (a + b) = g a + g b :=
      add_of_nat_comparison g
        (powered_nat f x hf r hr ((eq_div_iff (log_pos_of_binary f x h.1).ne').mp h.2))
        (powered_comp f x hf r hr)
    let p : RingHom (Classes.{t, v, w} I F) NNReal :=
      { toFun := g
        map_one' := map_one g
        map_zero' := map_zero g
        map_add' := law
        map_mul' := map_mul g }
    refine Exists.intro p (And.intro ?_ (fun a => rfl))
    intro a b hab
    exact NNReal.rpow_le_rpow (hf (regroup_mono x hab)) hr.le

/-- A positive-power normalization exists if and only if the binary
    diagonal survives with value strictly greater than one. -/
theorem exists_placed_power_iff (hf : Monotone f) :
    (Exists fun r : Real => And (0 < r)
      (Exists fun g : RingHom (Classes.{t, v, w} I F) NNReal =>
        And (Monotone g) (forall a, g a = placedValue f x a ^ r))) <->
      1 < placedValue.{u, v, w, t} f x 2 := by
  constructor
  case mp =>
    intro e
    exact ((placed_power_iff f x hf e.choose e.choose_spec.1).mp e.choose_spec.2).1
  case mpr =>
    intro pos
    have hr := div_pos log_two_pos (log_pos_of_binary f x pos)
    exact Exists.intro _ (And.intro hr ((placed_power_iff f x hf _ hr).mpr (And.intro pos rfl)))

/-- The binary scalar on the index list measures precisely the occupied set. -/
theorem labelPrice_range (hf : Monotone f) (a : Real) :
    labelPrice f a (Set.range x) =
      a / Real.log 2 * Real.log (placedValue.{u, v, w, t} f x 2 : Real) := by
  let i := Classical.arbitrary I
  have eq := bitPrice_shared f hf a (Set.range x) (x i) (Exists.intro i rfl)
    (ULift.up.{t} (ULift.up.{v} (Fin.mk 0 (show 0 < 2 from Nat.zero_lt_two))))
  rw [<- Nat.cast_two (R := Classes.{t, v, w} I F), placedValue_nat f x 2 Nat.zero_lt_two]
  rw [Fintype.card_ulift, Fintype.card_ulift, Fintype.card_fin, Nat.cast_two,
    div_self log_two_pos.ne', mul_one] at eq
  exact eq.symm

/-- With positive global scale the local scale detects exactly the
    placements on which a spectral normalization exists. -/
theorem labelPrice_range_pos_iff (hf : Monotone f) {a : Real} (ha : 0 < a) :
    0 < labelPrice f a (Set.range x) <-> 1 < placedValue.{u, v, w, t} f x 2 := by
  rw [labelPrice_range.{u, v, w, t} f x hf]
  constructor
  case mp =>
    intro h
    refine (one_le_placed_two f x hf).lt_of_ne ?_
    intro e
    rw [<- e, NNReal.coe_one, Real.log_one, mul_zero] at h
    exact (lt_irrefl _) h
  case mpr => exact fun h => mul_pos (div_pos ha log_two_pos) (log_pos_of_binary f x h)

/-- At zero local scale all nonzero grouped tensors have zero price,
    including when the ambient scale itself is zero. -/
theorem bitPrice_regroup_zero (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (h : labelPrice f a (Set.range x) = 0) {b : Classes.{t, v, w} I F}
    (hb : Not (b = 0)) : bitPrice f a (regroup x b) = 0 := by
  rcases ha.eq_or_lt with e | pos
  case inl => rw [bitPrice, <- e, zero_div, zero_mul]
  case inr =>
    have c := mt (labelPrice_range_pos_iff.{u, v, w, t} f x hf pos).mpr h.not_gt
    have d := le_antisymm (le_of_not_gt c) (one_le_placed_two f x hf)
    change a / Real.log 2 * Real.log (placedValue f x b : Real) = 0
    rw [placedValue_eq_one f x hf d hb, NNReal.coe_one, Real.log_one, mul_zero]

/-- A single normalized point realizes the prices of every nonzero
    class on the original list, allowing coincident placements. -/
theorem exists_regroup_spectrum (hf : Monotone f) {a : Real} (ha : 0 < a)
    (h : 0 < labelPrice f a (Set.range x)) :
    Exists fun g : RingHom (Classes.{t, v, w} I F) NNReal =>
      And (Monotone g) (forall b, Not (b = 0) ->
        bitPrice f a (regroup x b) = bitPrice g (labelPrice f a (Set.range x)) b) := by
  have p := (labelPrice_range_pos_iff.{u, v, w, t} f x hf ha).mp h
  have lp := log_pos_of_binary f x p
  have hr := div_pos log_two_pos lp
  have e := (placed_power_iff f x hf _ hr).mpr (And.intro p rfl)
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro b hb
  have lo : 1 <= placedValue f x b := by
    simpa only [map_one] using
      (show Monotone (placedValue.{u, v, w, t} f x) from
        fun _ _ hab => hf (regroup_mono x hab)) (one_le_of_ne_zero hb)
  have pos := NNReal.coe_pos.mpr (zero_lt_one.trans_le lo)
  change a / Real.log 2 * Real.log (placedValue f x b : Real) = _
  rw [bitPrice, e.choose_spec.2 b, NNReal.coe_rpow, Real.log_rpow pos,
    labelPrice_range.{u, v, w, t} f x hf, <- mul_assoc]
  congr 1
  rw [div_mul_div_comm, mul_assoc, mul_comm (Real.log (placedValue.{u, v, w, t} f x 2 : Real))]
  rw [mul_div_assoc, div_self (mul_pos log_two_pos lp).ne', mul_one]

end Classes

end TensorGeometry

end
