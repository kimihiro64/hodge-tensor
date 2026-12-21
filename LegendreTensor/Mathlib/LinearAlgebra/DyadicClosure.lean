/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Two-error approximation of rational subspaces

An approximation by an element of a rational subspace has a large
divisible error and a small rational error in fixed, finitely many
directions. Only the multiplier of the target and the divisible error
need to have controlled dyadic valuations. Approximants themselves
can have arbitrary denominators.
-/

set_option autoImplicit false

noncomputable section

namespace Submodule

universe u v

variable {V : Type u} [AddCommGroup V] [Module Rat V] {I : Type v} [Fintype I]

/-- At scale B the common multiplier is a power of two times an odd
integer. Divisibility of the high error must exceed that power by B
bits. Both errors refer to the same element of the subspace. -/
def DyadicApprox (S : Submodule Rat V) (x : V) (g : I -> V) (B : Nat) : Prop :=
  Exists fun t : Nat => Exists fun u : Int => And (IsCoprime (2 : Int) u)
    (Exists fun z : I -> Int => Exists fun e : I -> Rat =>
      And (forall i, |e i| * (B : Rat) <= 1)
        (Membership.mem S (HSMul.hSMul ((2 : Rat) ^ t * u) x -
          Finset.univ.sum fun i =>
            HSMul.hSMul ((2 : Rat) ^ (t + B) * z i + e i) (g i))))

omit [Fintype I] in
/-- An integral observer on the prescribed directions, vanishing on the
entire subspace and positive on a prescribed exterior vector. -/
theorem exists_integral_observer [Finite I] {S : Submodule Rat V} {x : V}
    (hx : Not (Membership.mem S x)) (g : I -> V) :
    Exists fun f : LinearMap (RingHom.id Rat) V Rat =>
      Exists fun D : Nat => Exists fun b : I -> Int =>
      And (S <= LinearMap.ker f) (And (0 < D)
        (And (f x = (D : Rat)) (forall i, f (g i) = (b i : Rat)))) := by
  let _ := Fintype.ofFinite I
  classical
  refine Exists.elim (Submodule.exists_le_ker_of_notMem hx) (fun l hl => ?_)
  let w : LinearMap (RingHom.id Rat) V Rat := HSMul.hSMul (1 / l x) l
  have wx : w x = 1 := by
    change 1 / l x * l x = 1
    exact div_mul_cancel_of_imp (fun h => (hl.1 h).elim)
  let D := Finset.univ.prod fun i => (w (g i)).den
  have pos : 0 < D := Finset.prod_pos fun i _ => (w (g i)).den_pos
  have integral (i : I) : Exists fun b : Int => (D : Rat) * w (g i) = (b : Rat) := by
    have h : Dvd.dvd (w (g i)).den D :=
      Finset.dvd_prod_of_mem (fun j => (w (g j)).den) (Finset.mem_univ i)
    refine Exists.elim h (fun c hc => ?_)
    refine Exists.intro ((c : Int) * (w (g i)).num) ?_
    rw [hc, Nat.cast_mul, mul_comm _ (c : Rat), mul_assoc, Rat.den_mul_eq_num,
      Int.cast_mul, Int.cast_natCast]
  refine Exists.intro (HSMul.hSMul (D : Rat) w) (Exists.intro D
    (Exists.intro (fun i => (integral i).choose) (And.intro ?_
      (And.intro pos (And.intro ?_ (fun i => (integral i).choose_spec))))))
  next =>
    intro y hy
    have h : l y = 0 := hl.2 hy
    change (D : Rat) * (1 / l x * l y) = 0
    rw [h, mul_zero, mul_zero]
  next =>
    change (D : Rat) * w x = (D : Rat)
    rw [wx, mul_one]

/-- An integer represented by a sufficiently small rational error sum is zero. -/
theorem integer_error_zero {B : Nat} {b : I -> Int} {e : I -> Rat} {r : Int}
    (cost : Finset.univ.sum (fun i => |b i|) < (B : Int))
    (small : forall i, |e i| * (B : Rat) <= 1)
    (residual : (r : Rat) = Finset.univ.sum fun i => e i * (b i : Rat)) :
    r = 0 := by
  have h : |(r : Rat)| * B < (B : Rat) := by
    rw [residual]
    calc
      _ <= (Finset.univ.sum fun i => |e i * (b i : Rat)|) * B :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      _ <= Finset.univ.sum (fun i => |(b i : Rat)|) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, mul_right_comm]
        exact (mul_le_mul_of_nonneg_right (small i) (abs_nonneg _)).trans (one_mul _).le
      _ < _ := by exact_mod_cast cost
  by_contra hr
  have one : (1 : Int) <= |r| := by
    have hpos : 0 < |r| := abs_pos.mpr hr
    omega
  have le : (1 : Rat) <= |(r : Rat)| := by exact_mod_cast one
  exact (not_le.mpr h) ((one_mul (B : Rat)).symm.le.trans
    (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)))

/-- Explicit obstruction at a single finite precision, with no estimate
on the size of the odd multiplier or the subspace approximant. -/
theorem not_dyadicApprox_of_observer {S : Submodule Rat V} {x : V} {g : I -> V}
    {f : LinearMap (RingHom.id Rat) V Rat} {D B : Nat} {b : I -> Int}
    (ann : S <= LinearMap.ker f) (pos : 0 < D) (fx : f x = (D : Rat))
    (fg : forall i, f (g i) = (b i : Rat))
    (cost : Finset.univ.sum (fun i => |b i|) < (B : Int))
    (gap : D < 2 ^ B) : Not (S.DyadicApprox x g B) := by
  intro data
  refine Exists.elim data (fun t ht => ?_)
  refine Exists.elim ht (fun u hu => ?_)
  refine Exists.elim hu.2 (fun z hz => ?_)
  refine Exists.elim hz (fun e he => ?_)
  let Z : Int := Finset.univ.sum fun i => z i * b i
  let r : Int := 2 ^ t * u * D - 2 ^ (t + B) * Z
  have eq := LinearMap.mem_ker.mp (ann he.2)
  simp only [map_sub, map_smul, map_sum, smul_eq_mul, fg, fx, add_mul,
    Finset.sum_add_distrib] at eq
  have res : (r : Rat) = Finset.univ.sum fun i => e i * (b i : Rat) := by
    simp only [r, Z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Int.cast_sum, Finset.mul_sum, <- mul_assoc]
    exact sub_eq_iff_eq_add'.mpr (sub_eq_zero.mp eq)
  have h := sub_eq_zero.mp (integer_error_zero cost he.1 res)
  have dv : Dvd.dvd ((2 : Int) ^ B) ((D : Int)) := by
    apply hu.1.pow_left.dvd_of_dvd_mul_left
    refine Exists.intro Z ?_
    have a : (2 : Int) ^ t * (u * D) = 2 ^ t * (2 ^ B * Z) := by
      rw [<- mul_assoc, <- mul_assoc, <- pow_add]
      exact h
    have hp : (0 : Int) < 2 ^ t := by positivity
    exact le_antisymm (le_of_mul_le_mul_left a.le hp) (le_of_mul_le_mul_left a.ge hp)
  have dn : Dvd.dvd ((2 : Nat) ^ B) D := by exact_mod_cast dv
  exact (not_le.mpr gap) (Nat.le_of_dvd pos dn)

/-- Rational subspace membership is equivalent to simultaneous approximation
at arbitrarily high precision in any fixed finite family of directions. -/
theorem mem_iff_dyadicApprox (S : Submodule Rat V) (x : V) (g : I -> V) :
    Membership.mem S x <-> forall B : Nat, S.DyadicApprox x g B := by
  constructor
  next =>
    intro hx B
    refine Exists.intro 0 (Exists.intro 1 (And.intro isCoprime_one_right
      (Exists.intro (fun _ => 0) (Exists.intro (fun _ => 0) (And.intro ?_ ?_)))))
    next => intro i; simp
    next => simpa using hx
  next =>
    intro p
    by_contra hx
    refine Exists.elim (exists_integral_observer hx g) (fun f hf => ?_)
    refine Exists.elim hf (fun D hd => ?_)
    refine Exists.elim hd (fun b hb => ?_)
    let M := Finset.univ.sum fun i => |b i|
    let B := D + M.natAbs + 1
    have cost : M < (B : Int) := by unfold B; omega
    have gap : D < 2 ^ B := lt_of_le_of_lt (by unfold B; omega : D <= B) Nat.lt_two_pow_self
    exact not_dyadicApprox_of_observer hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 cost gap (p B)

end Submodule

end
