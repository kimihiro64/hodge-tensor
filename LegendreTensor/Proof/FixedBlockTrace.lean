/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Modular trace reconstruction

When a trace modulo a fixed integer is the sum of local readings, and
the multiplier is zero at the excluded readings, the numerator admits
an integral symmetric-power lift supported on the retained readings.
This is the modular reconstruction step, not the construction of the
number field or the real approximation.
-/

set_option autoImplicit false

namespace LegendreTensor.FixedBlock

open scoped BigOperators

/-- A common numerator can be reconstructed modulo the given modulus
from one symmetric power per retained trace coordinate. -/
theorem split_trace_lift {A α ι κ : Type*} [CommRing A] [Fintype α]
    [Fintype κ] (M : ℕ) (tr : A → ℤ)
    (φ : α → A →+* ZMod M)
    (htr : ∀ a : A, (tr a : ZMod M) = ∑ j, φ j a)
    (J : Finset α) (γ : A) (x : ι → A)
    (hzero : ∀ j : α, j ∉ J → φ j γ = 0) :
    ∃ a : α → ℤ, ∃ v : α → ι → ℤ, ∀ I : κ → ι,
      (M : ℤ) ∣
        (tr (γ * ∏ l, x (I l)) - ∑ j ∈ J, a j * ∏ l, v j (I l)) := by
  classical
  choose a ha using fun j : α => ZMod.intCast_surjective (φ j γ)
  choose v hv using fun (j : α) (i : ι) => ZMod.intCast_surjective (φ j (x i))
  refine ⟨a, v, fun I => ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
  push_cast
  rw [htr, sub_eq_zero]
  change (∑ j, φ j (γ * ∏ l, x (I l))) =
    (Int.castRingHom (ZMod M)) (∑ j ∈ J, a j * ∏ l, v j (I l))
  simp only [map_sum, map_mul, map_prod, Int.coe_castRingHom, ha, hv]
  symm
  apply Finset.sum_subset (Finset.subset_univ J)
  intro j _ hj
  simp [hzero j hj]


/-- Coordinatewise integral rounding in a supplied real basis, with the
error paid once per row of the embedding matrix. No conditioning bound
on the inverse is needed. -/
theorem rounding_in_embedding_basis {ι : Type*} [Fintype ι]
    (B : ι → ι → ℝ) (u : ι → ℝ) :
    ∃ z : ι → ℤ, ∀ i : ι,
      |(∑ j, B i j * (z j : ℝ)) - (∑ j, B i j * u j)| ≤
        ∑ j, |B i j| := by
  classical
  refine ⟨fun j => ⌊u j⌋, fun i => ?_⟩
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    |∑ j, B i j * (((⌊u j⌋ : ℤ) : ℝ) - u j)| ≤
        ∑ j, |B i j * (((⌊u j⌋ : ℤ) : ℝ) - u j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      have hfloor : |((⌊u j⌋ : ℤ) : ℝ) - u j| ≤ 1 := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · have h := Int.lt_floor_add_one (u j)
          linarith
        · have h := Int.floor_le (u j)
          linarith
      exact mul_le_of_le_one_right (abs_nonneg _) hfloor

end LegendreTensor.FixedBlock
