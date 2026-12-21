/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.AlternatingPivot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Detecting a quotient by area measurements

Use the area with an auxiliary vector and the areas with the
given columns as simultaneous measurements. If one auxiliary
measurement is regular, these detect the whole kernel of the
two-row map on the columns.

After passage to the quotient append the two output rows to a
list of measurements. Any common factor of the maximal minors
of the measurement rows divides the enlarged determinant.
In an adapted frame the enlarged determinant specializes to a
single maximal minor.
-/

set_option autoImplicit false
open AlternatingPivot Matrix

namespace DeterminantDescent

variable {R : Type*} [CommRing R]

/-- Two area tests detect zero even if their pivot is a nonunit.
Regularity is enough for cancellation. -/
theorem zero_of_areas (z p x : Prod R R) (reg : IsLeftRegular (area z p))
    (hz : area z x = 0) (hp : area x p = 0) : x = 0 := by
  apply Prod.ext
  next =>
    change x.1 = 0
    apply reg
    change area z p * x.1 = area z p * 0
    calc
      _ = area x p * z.1 + area z x * p.1 := by unfold area; ring
      _ = _ := by rw [hp, hz, zero_mul, zero_mul, zero_add, mul_zero]
  next =>
    change x.2 = 0
    apply reg
    change area z p * x.2 = area z p * 0
    calc
      _ = area x p * z.2 + area z x * p.2 := by unfold area; ring
      _ = _ := by rw [hp, hz, zero_mul, zero_mul, zero_add, mul_zero]

variable {V I : Type*} [AddCommGroup V] [Module R V]

/-- No assumption on the rank of the array of ordinary minors. -/
theorem kernel_iff (b : LinearMap (RingHom.id R) V (Prod R R))
    (z : Prod R R) (d : I -> V) (i : I) (reg : IsLeftRegular (area z (b (d i))))
    (x : V) : b x = 0 <->
      area z (b x) = 0 /\ forall j, area (b x) (b (d j)) = 0 := by
  constructor
  next =>
    intro h
    simp [h, area]
  next =>
    intro h
    exact zero_of_areas z (b (d i)) (b x) reg h.1 (h.2 i)

/-- A simultaneous measurement kernel can be removed while
preserving surjectivity of the original quotient. -/
theorem descend (b : LinearMap (RingHom.id R) V (Prod R R))
    (onto : Function.Surjective b) (z : Prod R R) (d : I -> V) (i : I)
    (reg : IsLeftRegular (area z (b (d i)))) (k : Submodule R V)
    (hz : forall x, Membership.mem k x -> area z (b x) = 0)
    (hm : forall x, Membership.mem k x -> forall j, area (b x) (b (d j)) = 0) :
    exists c, LinearMap.comp c k.mkQ = b /\ Function.Surjective c := by
  have le : k <= b.ker := by
    intro x hx
    exact LinearMap.mem_ker.mpr ((kernel_iff b z d i reg x).mpr
      (And.intro (hz x hx) (hm x hx)))
  refine Exists.intro (k.liftQ b le) (And.intro rfl ?_)
  intro y
  exact (onto y).elim fun x hx => Exists.intro (k.mkQ x) hx

variable {n : Nat}

/-- Delete the two output rows and an ordered pair of columns. -/
def minor (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (i : Fin (n + 2)) (j : Fin (n + 1)) : Matrix (Fin n) (Fin n) R :=
  (A.submatrix Fin.succ i.succAbove).submatrix Fin.succ j.succAbove

/-- Laplace expansion keeps the entire common divisor. -/
theorem dvd_det (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (a : R)
    (common : forall i j, Dvd.dvd a (minor A i j).det) : Dvd.dvd a A.det := by
  rw [det_succ_row_zero]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_right
  rw [det_succ_row_zero]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_right (common i j) _

/-- Expansion at a normalized first row. -/
theorem det_step (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (pivot : A 0 0 = 1) (zero : forall i : Fin n, A 0 i.succ = 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [pivot, zero]

/-- At a normalized pair of output rows the same enlarged determinant
reads the indicated minor, including when it is not a unit. -/
theorem det_at_frame (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (p : A 0 0 = 1) (row : forall i : Fin (n + 1), A 0 i.succ = 0)
    (q : A (Fin.succ 0) (Fin.succ 0) = 1)
    (tail : forall i : Fin n, A (Fin.succ 0) i.succ.succ = 0) :
    A.det = (minor A 0 0).det := by
  rw [det_step A p row, det_step _ q tail]
  simp only [minor, Fin.succAbove_zero]

/-- Numerical consequence of a moving linear system of degree u
with base length e. Here n measures positivity, q is the square of
the polarization, r is the number of retained rows, d is the degree
of an input line on the curve, and s is the second line degree
against the polarization. No strict inequality in the cost is needed. -/
theorem degree_cost (n q r d s u e : Nat) (hq : 0 < q)
    (small : 2 * u <= n * q) (compare : n * u <= r * d + e)
    (base : e * q <= u * u) (read : n * s <= e) :
    n ^ 3 * s * q <= (2 * r * d) ^ 2 := by
  have twice : 2 * e <= n * u := by
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      _ = 2 * (e * q) := by ring
      _ <= 2 * (u * u) := Nat.mul_le_mul_left _ base
      _ = (2 * u) * u := by ring
      _ <= (n * q) * u := Nat.mul_le_mul_right _ small
      _ = _ := by ring
  have bound : n * u <= 2 * r * d := by
    rw [mul_assoc 2 r d]
    omega
  calc
    _ = n ^ 2 * (n * s * q) := by ring
    _ <= n ^ 2 * (u * u) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ read).trans base)
    _ = (n * u) * (n * u) := by ring
    _ <= (2 * r * d) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul bound bound

/-- Use the complete size of the available lift, including the
boundary where the bound for the moving part is exactly half. -/
theorem cost_of_lift (n q r d s u e m : Nat) (hq : 0 < q)
    (size : 2 * r * m <= n) (moving : u <= r * m * q)
    (compare : n * u <= r * d + e) (base : e * q <= u * u)
    (read : n * s <= e) : n ^ 3 * s * q <= (2 * r * d) ^ 2 := by
  apply degree_cost n q r d s u e hq _ compare base read
  calc
    _ <= 2 * (r * m * q) := Nat.mul_le_mul_left _ moving
    _ = 2 * r * m * q := by ring
    _ <= n * q := Nat.mul_le_mul_right _ size

/-- Either the degree already reaches the interpolation threshold
or the eight-row estimate forces the cubic lower bound on its square. -/
theorem eight_rows (n q d s : Nat) (hq : 0 < q)
    (lift : 2 * d < 4 + (n / 16) ^ 2 * q ->
      exists r u e : Nat, r <= 8 /\ u <= r * (n / 16) * q /\
        n * u <= r * d + e /\ e * q <= u * u /\ n * s <= e) :
    4 + (n / 16) ^ 2 * q <= 2 * d \/ n ^ 3 * s * q <= 256 * d ^ 2 := by
  by_cases enough : 2 * d < 4 + (n / 16) ^ 2 * q
  next =>
    apply Or.inr
    refine (lift enough).elim fun r hr => hr.elim fun u hu => hu.elim fun e he => ?_
    have size : 2 * r * (n / 16) <= n := by
      have h := Nat.mul_le_mul_right (n / 16) (Nat.mul_le_mul_left 2 he.1)
      exact h.trans (by omega)
    have bound := cost_of_lift n q r d s u e (n / 16) hq size
      he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2
    have h := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 he.1)
    calc
      _ <= (2 * r * d) ^ 2 := bound
      _ <= (2 * 8 * d) ^ 2 := by
        rw [pow_two, pow_two]
        exact Nat.mul_le_mul h h
      _ = _ := by ring
  next => exact Or.inl (by omega)

end DeterminantDescent
