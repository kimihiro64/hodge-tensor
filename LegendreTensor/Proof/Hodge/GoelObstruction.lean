/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AbsoluteHodge.Paper.Statements
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# What polarization and graph size force

A dyadic integral isometric involution can fail Goel's short relation condition
on every band, even for a vector of positive integral norm. This is a test of
linear hypotheses. No geometric realization of the involution is claimed.
-/

set_option autoImplicit false

open Polynomial AbsoluteHodge

namespace LegendreTensor.Hodge

open scoped Polynomial

/-- Lift a root of X^2 + X - 4, whose derivative is a unit at zero. -/
theorem exists_root : Exists fun r : PadicInt 2 => r ^ 2 = 17 := by
  let F : Polynomial Int := X ^ 2 + X - C 4
  have small : Norm.norm (aeval (0 : PadicInt 2) F) <
      Norm.norm (aeval (0 : PadicInt 2) F.derivative) ^ 2 := by
    norm_num [F, derivative_pow, map_ofNat]
    apply (PadicInt.norm_lt_one_iff_dvd _).mpr
    refine Exists.intro 2 ?_
    norm_num
  refine Exists.elim (hensels_lemma small) (fun z hz => ?_)
  have eq := hz.1
  norm_num [F, map_ofNat] at eq
  refine Exists.intro (2 * z + 1) ?_
  linear_combination 4 * eq

/-- Neither root comes from the rational field. -/
theorem irrational_root (r : PadicInt 2) (h : r ^ 2 = 17) :
    Not (IsRationalPadic (r : Padic 2)) := by
  intro rat
  refine Exists.elim rat (fun q hq => ?_)
  have hh : q ^ 2 = 17 := by
    apply (Rat.cast_injective : Function.Injective (fun x : Rat => (x : Padic 2)))
    have hw := congrArg (fun x : PadicInt 2 => (x : Padic 2)) h
    change (q : Padic 2) = _ at hq
    push_cast at hw
    push_cast
    rw [hq]
    exact hw
  have hs : IsSquare ((17 : Nat) : Rat) := Exists.intro q (by
    norm_num
    rw [<- pow_two, hh])
  refine Exists.elim (Rat.isSquare_natCast_iff.mp hs) (fun k hk => ?_)
  by_cases le : k <= 4
  next =>
    have := Nat.mul_le_mul le le
    omega
  next =>
    have := Nat.mul_le_mul (show 5 <= k by omega) (show 5 <= k by omega)
    omega

/-- Polarization and a finite orbit alone cannot produce the short relations
required in Theorem 1.1. Both the band and starting scale are arbitrary. -/
theorem isometric_counterexample :
    Exists fun r : PadicInt 2 =>
    Exists fun T : Prod (PadicInt 2) (PadicInt 2) -> Prod (PadicInt 2) (PadicInt 2) =>
      And (And (r ^ 2 = 17) (forall (c : PadicInt 2) x y,
        T (HSMul.hSMul c x + y) = HSMul.hSMul c (T x) + T y))
      (And (forall x, T (T x) = x)
        (And (forall x, (T x).1 ^ 2 + (T x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2)
          (And (T (4, 1) = (r, 0)) (forall B n0 : Nat, 1 <= B ->
            Not (forall n : Nat, n0 <= n -> Exists fun a : Int => Exists fun b : Int =>
              And (Or (Not (a = 0)) (Not (b = 0)))
                (And (|(a : Real)| < (2 : Real) ^ ((3 * B * n : Real) / 2))
                  (And (|(b : Real)| < (2 : Real) ^ ((3 * B * n : Real) / 2))
                    (Dvd.dvd ((2 : PadicInt 2) ^ (5 * B * n))
                      ((a : PadicInt 2) + b * r))))))))) := by
  refine Exists.elim exists_root (fun r hr => ?_)
  have h17 : IsUnit (17 : PadicInt 2) := by
    by_contra hn
    have dv := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    have d : Dvd.dvd ((2 : Nat) : PadicInt 2) 1 := by
      have e : (1 : PadicInt 2) = 17 - (2 : Nat) * (8 : PadicInt 2) := by norm_num
      rw [e]
      exact dvd_sub dv (dvd_mul_right _ _)
    exact (PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd _).mpr d)) isUnit_one
  have hunit : IsUnit r := isUnit_of_mul_isUnit_left (show IsUnit (r * r) by
    rw [<- pow_two, hr]
    exact h17)
  let w := (hunit.unit.inv : PadicInt 2)
  have hw : r * w = 1 := hunit.unit.val_inv
  let T : Prod (PadicInt 2) (PadicInt 2) -> Prod (PadicInt 2) (PadicInt 2) :=
    fun x => (w * (4 * x.1 + x.2), w * (x.1 - 4 * x.2))
  have sq : w ^ 2 * 17 = 1 := by rw [<- hr, <- mul_pow, mul_comm w, hw, one_pow]
  refine Exists.intro r (Exists.intro T
    (And.intro (And.intro hr ?_) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
  next =>
    intro c x y
    apply Prod.ext
    next =>
      change w * (4 * (c * x.1 + y.1) + (c * x.2 + y.2)) =
        c * (w * (4 * x.1 + x.2)) + w * (4 * y.1 + y.2)
      ring
    next =>
      change w * (c * x.1 + y.1 - 4 * (c * x.2 + y.2)) =
        c * (w * (x.1 - 4 * x.2)) + w * (y.1 - 4 * y.2)
      ring
  next =>
    intro x
    apply Prod.ext
    next => dsimp [T]; linear_combination x.1 * sq
    next => dsimp [T]; linear_combination x.2 * sq
  next =>
    intro x
    dsimp [T]
    linear_combination (x.1 ^ 2 + x.2 ^ 2) * sq
  next =>
    apply Prod.ext
    next =>
      dsimp [T]
      linear_combination -w * hr + r * hw
    next => dsimp [T]; ring
  next =>
    intro B n0 hB h
    exact irrational_root r hr (dyadic_consecutive_determinant_rationality r B n0 hB h)

/-- A positive excess over the inactive graph baseline is both necessary
and sufficient for the given vectors to coincide. -/
theorem flag_excess_iff {V : Type} [AddCommGroup V] [Module Rat V]
    (x u : V) (B t : Real) (pos : 0 < t) :
    2 * B < wireFlagSize B 1 0 t (activeFlagGraphHeight Rat x u) 0 <-> x = u := by
  have g := odd_denominator_saturated_line_and_dr_lock.{0, 0, 0, 0, 0}.2.1 (k := Rat) x u
  classical
  unfold wireFlagSize activeFlagGraphHeight
  rw [if_congr g rfl rfl]
  split
  next h => exact iff_of_true (by linarith) h
  next h => exact iff_of_false (by linarith) h

end LegendreTensor.Hodge
