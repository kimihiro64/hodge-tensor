/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.DyadicClosure
import Mathlib.Algebra.Module.BigOperators

/-!
# Recovery through varying rational correspondences

The source and all source coordinates may change at every precision.
Only finitely many directions on the target are fixed. The signed
output of each row is tested after contraction, so cancellation is
retained and denominators of a geometric output are unrestricted.
-/

set_option autoImplicit false

noncomputable section

namespace Submodule

universe u v w r

variable {V : Type u} [AddCommGroup V] [Module Rat V]
    {W : Type v} [AddCommGroup W] [Module Rat W]
    {I : Type w} [Fintype I] {J : Type r} [Fintype J]

/-- Contract an error expansion without any entrywise relaxation. -/
theorem map_sum_coordinates (C : LinearMap (RingHom.id Rat) W V)
    (h : J -> W) (g : I -> V) (a : I -> J -> Rat)
    (rows : forall j, C (h j) = Finset.univ.sum fun i => HSMul.hSMul (a i j) (g i))
    (e : J -> Rat) :
    C (Finset.univ.sum fun j => HSMul.hSMul (e j) (h j)) =
      Finset.univ.sum fun i =>
        HSMul.hSMul (Finset.univ.sum fun j => e j * a i j) (g i) := by
  simp_rw [map_sum, map_smul, rows, Finset.smul_sum, <- mul_smul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_smul]

/-- Only the contracted large error has to be divisible. The source
coordinates, matrix and small error can all be rational. -/
theorem dyadicApprox_of_contraction {S : Submodule Rat V} {P : Submodule Rat W}
    {x : V} {y : W} {g : I -> V} {h : J -> W}
    {C : LinearMap (RingHom.id Rat) W V} {a : I -> J -> Rat}
    {t B : Nat} {u : Int} {z e : J -> Rat}
    (preserves : P <= S.comap C)
    (signal : C y = HSMul.hSMul ((2 : Rat) ^ t * u) x)
    (odd : IsCoprime (2 : Int) u)
    (rows : forall j, C (h j) = Finset.univ.sum fun i => HSMul.hSMul (a i j) (g i))
    (output : Membership.mem P
      (y - Finset.univ.sum fun j => HSMul.hSMul (z j + e j) (h j)))
    (high : forall i, Exists fun b : Int =>
      (Finset.univ.sum fun j => z j * a i j) = (2 : Rat) ^ (t + B) * b)
    (low : forall i, |Finset.univ.sum fun j => e j * a i j| * (B : Rat) <= 1) :
    S.DyadicApprox x g B := by
  let b : I -> Int := fun i => (high i).choose
  have hb (i : I) : (Finset.univ.sum fun j => z j * a i j) =
      (2 : Rat) ^ (t + B) * b i := (high i).choose_spec
  refine Exists.intro t (Exists.intro u (And.intro odd
    (Exists.intro b
      (Exists.intro _ (And.intro low ?_)))))
  have hp := Submodule.mem_comap.mp (preserves output)
  rw [map_sub, signal, map_sum_coordinates C h g a rows] at hp
  simp_rw [add_mul, Finset.sum_add_distrib, hb] at hp
  exact hp

/-- A row norm estimate suffices when the signed output is unavailable. -/
theorem abs_row_mul_le_one {e a : J -> Rat} {K : Rat} {B : Nat}
    (pos : 0 < K) (row : (Finset.univ.sum fun j => |a j|) <= K)
    (small : forall j, |e j| * (B : Rat) * K <= 1) :
    |Finset.univ.sum fun j => e j * a j| * (B : Rat) <= 1 := by
  apply le_of_mul_le_mul_right _ pos
  rw [one_mul, mul_assoc]
  calc
    _ <= (Finset.univ.sum fun j => |e j * a j|) * ((B : Rat) * K) :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (mul_nonneg (Nat.cast_nonneg _) pos.le)
    _ <= Finset.univ.sum (fun j => |a j|) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, mul_right_comm, <- mul_assoc]
      exact (mul_le_mul_of_nonneg_right (small j) (abs_nonneg _)).trans (one_mul _).le
    _ <= K := row

/-- The high-error test for an integral incidence matrix with the required
extra dyadic precision. No bound on the size or number of coefficients enters. -/
theorem dyadic_row_divisible (a z : J -> Int) {k t B : Nat} (bits : t + B <= k) :
    Exists fun b : Int =>
      (Finset.univ.sum fun j => ((2 : Rat) ^ k * z j) * a j) =
        (2 : Rat) ^ (t + B) * b := by
  refine Exists.intro (2 ^ (k - (t + B)) * (Finset.univ.sum fun j => z j * a j)) ?_
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum]
  rw [<- mul_assoc, <- pow_add, Nat.add_sub_of_le bits, Finset.mul_sum]
  simp only [mul_assoc]

/-- A correspondence returning the n-th power of a pairing sends an
approximate cycle upstairs to the required base approximation. The pair
can involve complementary degrees. There is no self-pairing assumption. -/
theorem dyadicApprox_of_paired_power {S : Submodule Rat V} {P : Submodule Rat W}
    {x : V} {y : W} {g : I -> V} {h : J -> W}
    {C : LinearMap (RingHom.id Rat) W V} {a : I -> J -> Int}
    {n v B k : Nat} {u : Int} {z : J -> Int} {e : J -> Rat} {K : Rat}
    (preserves : P <= S.comap C)
    (signal : C y = HSMul.hSMul (((2 : Rat) ^ v * u) ^ n) x)
    (odd : IsCoprime (2 : Int) u)
    (rows : forall j, C (h j) =
      Finset.univ.sum fun i => HSMul.hSMul (a i j : Rat) (g i))
    (output : Membership.mem P
      (y - Finset.univ.sum fun j => HSMul.hSMul ((2 : Rat) ^ k * z j + e j) (h j)))
    (bits : v * n + B <= k)
    (pos : 0 < K)
    (cost : forall i, (Finset.univ.sum fun j => |(a i j : Rat)|) <= K)
    (small : forall j, |e j| * (B : Rat) * K <= 1) :
    S.DyadicApprox x g B := by
  have eq : C y = HSMul.hSMul ((2 : Rat) ^ (v * n) * (u ^ n : Int)) x := by
    rw [signal, mul_pow, pow_mul, Int.cast_pow]
  exact dyadicApprox_of_contraction (a := fun i j => (a i j : Rat))
    (z := fun j => (2 : Rat) ^ k * z j) (e := e)
    preserves eq odd.pow_right rows output
    (fun i => dyadic_row_divisible (a i) z bits)
    (fun i => abs_row_mul_le_one pos (cost i) small)

end Submodule

end
