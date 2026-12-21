/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Simultaneous growth along an integral parabolic orbit

For an isometry T and a vector v assume that the second difference
of its orbit is a multiple of a fixed vector f. A negative square of
the first difference forces a positive second difference when paired
with any test of positive f-degree. One iterate works simultaneously
for a finite set of tests. A separate inequality controls every positive
degree test of square at least -2 from a single square bound.
-/

set_option autoImplicit false
namespace ParabolicOrbit

variable {V : Type*} [AddCommGroup V]
    (B : LinearMap.BilinForm Int V) (T : LinearMap (RingHom.id Int) V V)
    {v u f : V} {m : Int}
    (iso : forall x y, B (T x) (T y) = B x y)
    (fixed : T f = f) (first : T v = v + u) (second : T u = u + HSMul.hSMul m f)

include iso fixed first second in
/-- The sign of the quadratic term follows from the isometry. -/
theorem positive_step (deg : 0 < B f v) (neg : B u u < 0) : 0 < m := by
  have ortho := iso f v
  rw [fixed, first, map_add] at ortho
  have foo : B f u = 0 := by omega
  have h := iso u v
  rw [second, first, map_add B, LinearMap.add_apply, map_add, map_smul,
    LinearMap.smul_apply, smul_eq_mul, map_add, foo, add_zero] at h
  by_contra hm
  have bad := Int.mul_nonpos_of_nonpos_of_nonneg (show m <= 0 by omega)
    (show 0 <= B f v by omega)
  omega

include fixed first second in
/-- Exact integral formula, doubled to avoid division by two. -/
theorem pairing (c : V) (n : Nat) :
    2 * B (Nat.iterate T n v) c =
      2 * B v c + (n : Int) * (2 * B u c + ((n : Int) - 1) * (m * B f c)) := by
  have step (i : Nat) :
      T (Nat.iterate T i v) = Nat.iterate T i v + Nat.iterate T i u /\
      T (Nat.iterate T i u) = Nat.iterate T i u + HSMul.hSMul m f := by
    induction i with
    | zero => exact And.intro first second
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact And.intro
        ((congrArg T ih.1).trans (map_add T _ _))
        ((congrArg T ih.2).trans (by rw [map_add, map_smul, fixed]))
  have lin (i : Nat) :
      B (Nat.iterate T i u) c = B u c + (i : Int) * (m * B f c) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', (step i).2, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, ih, Int.natCast_succ]
      ring1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', (step n).1, map_add, LinearMap.add_apply,
      mul_add, ih, lin, Int.natCast_succ]
    ring1

include iso fixed first second in
/-- All sufficiently late iterates exceed the requested bounds for
all members of one finite family simultaneously. -/
theorem simultaneous (deg : 0 < B f v) (neg : B u u < 0)
    (s : Finset V) (bound : V -> Int) :
    exists N : Nat, forall n : Nat, N <= n ->
      forall c, Membership.mem s c -> 0 < B f c -> bound c < B (Nat.iterate T n v) c := by
  classical
  have hm := positive_step B T iso fixed first second deg neg
  induction s using Finset.induction_on with
  | empty => exact Exists.intro 0 (fun _ _ c hc => (Finset.notMem_empty c hc).elim)
  | @insert a s _ ih =>
    refine ih.elim fun k hk => Exists.intro
      (k + 2 + (2 * bound a - 2 * B v a).toNat + (-2 * B u a).toNat) ?_
    intro n hn c hc hd
    rcases Finset.mem_insert.mp hc with he | hs
    next =>
      subst c
      have pos := Int.mul_pos hm hd
      have h1 := Int.mul_le_mul_of_nonneg_left (show 1 <= m * B f a by omega)
        (show 0 <= (n : Int) - 1 by omega)
      rw [mul_one] at h1
      have h2 := Int.mul_le_mul_of_nonneg_left
        (show 1 <= 2 * B u a + ((n : Int) - 1) * (m * B f a) by omega)
        (Int.natCast_nonneg n)
      rw [mul_one] at h2
      have h := pairing B T fixed first second a n
      omega
    next => exact hk n (by omega) c hs hd

include iso in
/-- Pairings against fixed tests are preserved at the same iterate. -/
theorem pairing_fixed (v c : V) (hc : T c = c) (n : Nat) :
    B (Nat.iterate T n v) c = B v c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := iso (Nat.iterate T n v) c
    rw [hc] at h
    exact h.trans ih

/-- Uniform separation from the weighted intersection inequality.
Here d and e are positive integral degrees, x and y are squares,
and z is the mixed pairing. -/
theorem separation {d e x y z : Int} (hd : 0 < d) (he : 0 < e)
    (hx : 2 * d ^ 2 + 4 * d < x) (hy : -2 <= y)
    (index : e ^ 2 * x + d ^ 2 * y <= 2 * d * e * z) : 2 < z := by
  have hp := Int.mul_pos hd he
  have hs : 0 <= d ^ 2 := by rw [pow_two]; exact Int.mul_nonneg (by omega) (by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left hy hs
  have h2 : e <= e ^ 2 := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 <= e by omega) (show 0 <= e by omega)
    rw [mul_one] at h
    rw [pow_two]
    exact h
  have h3 := Int.mul_le_mul_of_nonneg_right h2 (show 0 <= x by omega)
  have h4 := Int.mul_le_mul_of_nonneg_left (show 2 * d ^ 2 + 4 * d + 1 <= x by omega)
    (show 0 <= e by omega)
  have h5 := Int.mul_le_mul_of_nonneg_right (show 1 <= e by omega) hs
  by_contra h
  have h6 := Int.mul_le_mul_of_nonneg_left (show z <= 2 by omega)
    (show 0 <= 2 * d * e by rw [mul_assoc]; omega)
  rw [show e * (2 * d ^ 2 + 4 * d + 1) = 2 * (e * d ^ 2) + 4 * (d * e) + e by ring1] at h4
  rw [one_mul] at h5
  rw [show 2 * d * e * 2 = 4 * (d * e) by ring1] at h6
  omega

end ParabolicOrbit
