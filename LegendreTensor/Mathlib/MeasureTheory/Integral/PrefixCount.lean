/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Counting large entries by comparing prefix sums

A positive measure set on which a sequence stops after m terms gives an
upper bound on every longer prefix if its fluctuations have controlled
positive parts. Integrating at a variable prefix length then bounds the
expected number of initial terms above a given threshold.
-/

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsProbabilityMeasure mu]

private theorem integrable_excess {f : X -> Real} (hf : Integrable f mu) (a b : Real) :
    Integrable (fun y => max (a - f y - b) 0) mu :=
  (((integrable_const a).sub hf).sub (integrable_const b)).sup (integrable_const 0)

/-- A bound on the mean positive excess gives a pointwise upper bound when a
set of positive measure is known to lie below a fixed level. -/
theorem le_of_integral_excess_le {E : Set X} (hE : MeasurableSet E)
    (hpos : 0 < mu.real E) {f : X -> Real} (hf : Integrable f mu)
    {a b c M : Real} (hlow : forall y, Membership.mem E y -> f y <= M)
    (hex : integral mu (fun y => max (a - f y - b) 0) <= mu.real E * c) :
    a <= M + b + c := by
  have hle : E.indicator (fun _ => a - M - b) <= fun y => max (a - f y - b) 0 := by
    intro y
    by_cases h : Membership.mem E y
    case pos =>
      rw [Set.indicator_of_mem h]
      exact le_trans (by linarith [hlow y h]) (le_max_left _ _)
    case neg =>
      rw [Set.indicator_of_notMem h]
      exact le_max_right _ _
  have hi := integral_mono ((integrable_const _).indicator hE)
    (integrable_excess hf a b) hle
  rw [integral_indicator_const _ hE, smul_eq_mul] at hi
  by_contra! h
  exact (not_lt_of_ge (hi.trans hex))
    (mul_lt_mul_of_pos_left (by linarith) hpos)

/-- Sum of the first j entries of a family of real sequences. -/
def prefixMass (w : Nat -> X -> Real) (j : Nat) (x : X) : Real :=
  (Finset.range j).sum fun i => w i x

omit [MeasurableSpace X] in
/-- The excess beyond m can be tested at an arbitrary prefix length, even one
chosen after the point x. No independence of prefix lengths is required. -/
theorem prefixMass_count_le (w : Nat -> X -> Real) (m n : Nat) (x : X)
    {B L M : Real} (hB : B <= L)
    (hlarge : forall i, i < n -> L <= w i x)
    (hprefix : forall j, m <= j -> prefixMass w j x <= M + j * B) :
    (L - B) * n <= m * L + M - prefixMass w m x := by
  by_cases h : m <= n
  case pos =>
    have he := hprefix n h
    have hs : prefixMass w m x + ((n - m : Nat) : Real) * L <= prefixMass w n x := by
      conv => rhs; rw [<- Nat.add_sub_of_le h, prefixMass, Finset.sum_range_add]
      apply add_le_add_right
      have hsum := Finset.sum_le_sum (s := Finset.range (n - m))
        (f := fun _ => L) (g := fun i => w (m + i) x)
        (fun i hi => hlarge (m + i) (by have := Finset.mem_range.mp hi; omega))
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum
    rw [Nat.cast_sub h] at hs
    linarith
  case neg =>
    have hnm : (n : Real) <= m := Nat.cast_le.mpr (by omega)
    linarith [hprefix m le_rfl, mul_le_mul_of_nonneg_left hnm (sub_nonneg.mpr hB)]

/-- If a large enough part of the space has no entries after m, a bound on the
positive excess of each prefix there and of the m-th prefix on the whole space
bounds the average count of initial entries above L. -/
theorem integral_prefix_count_le (w : Nat -> X -> Real) (m : Nat)
    (n : X -> Nat) (z : X) {L t c u b : Real} (hgap : t + c <= L)
    {E : Set X} (hE : MeasurableSet E) (hpos : 0 < mu.real E)
    (hshort : forall y, Membership.mem E y -> forall i, m <= i -> w i y = 0)
    (hlarge : forall x i, i < n x -> L <= w i x)
    (hmax : forall y, prefixMass w m y <= prefixMass w m z)
    (hn : Integrable (fun x => (n x : Real)) mu)
    (hw : forall j, Integrable (prefixMass w j) mu)
    (hex : forall j, m <= j -> forall x,
      integral mu (fun y => max (prefixMass w j x - prefixMass w j y - j * t) 0) <=
        mu.real E * (j * c))
    (hbase : integral mu (fun y => max (prefixMass w m z - prefixMass w m y - m * u) 0)
      <= m * b) :
    (L - (t + c)) * integral mu (fun x => (n x : Real)) <= m * (L + u + b) := by
  have hp (x : X) (j : Nat) (hj : m <= j) :
      prefixMass w j x <= prefixMass w m z + j * (t + c) := by
    have he (y : X) (hy : Membership.mem E y) : prefixMass w j y <= prefixMass w m z := by
      apply le_trans _ (hmax y)
      conv => lhs; rw [<- Nat.add_sub_of_le hj, prefixMass, Finset.sum_range_add]
      simp [prefixMass, hshort y hy]
    linarith [le_of_integral_excess_le hE hpos (hw j) he (hex j hj x)]
  let excess := fun y => max (prefixMass w m z - prefixMass w m y - m * u) 0
  have he : Integrable excess mu := integrable_excess (hw m) _ _
  have hi := integral_mono (hn.const_mul (L - (t + c)))
    ((integrable_const (m * (L + u))).add he) (by
      intro x
      change (L - (t + c)) * (n x : Real) <= m * (L + u) + excess x
      have hx : prefixMass w m z - prefixMass w m x - m * u <= excess x := le_max_left _ _
      linarith [prefixMass_count_le w m (n x) x hgap (hlarge x) (hp x)])
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add (integrable_const _) he, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hi
  change integral mu excess <= _ at hbase
  linarith

end MeasureTheory
