/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectralComparison

/-!
# Asymptotic diagonal rate of a polynomial in network labels

Joint attainment gives the optimal upper estimate. For the converse,
use strict spectral comparison at a rational rate below the optimum.
A matching partition bound on every power keeps the cost of the
extra scalar multiplier linear, so its contribution vanishes after
taking roots. The zero polynomial is allowed.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} [Fintype S] [Nontrivial S] {F : Type w} [Field F]

section Powers

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {R : I -> S -> Prop}
    {K : I -> Type v} [forall i, Fintype (K i)] {J : Type*}

omit [Nontrivial S] [Nonempty I] [DecidableEq I] in
private theorem row_mul (F : Type w) [Field F] (R : I -> S -> Prop)
    (z : (i : I) -> K i) (e b : I -> Nat) :
    networkRow F R z e * networkRow F R z b = networkRow F R z (fun i => e i + b i) := by
  simp only [networkRow, pow_add, Finset.prod_mul_distrib]

private theorem tight_extra (h : MinimalNetwork R) (F : Type w) [Field F]
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i) (s : Finset J) (e : J -> I -> Nat)
    (n : Nat) (b : I -> Nat) :
    Exists fun d => TightDiagonal
      ((s.sum fun j => networkRow F R z (e j)) ^ n * networkRow F R z b) d := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero, one_mul]
    exact Exists.intro _ (h.tight F ne z b)
  | succ n ih =>
    rw [pow_succ, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Exists.intro _ (tightDiagonal_sum s _
      (fun j => (ih (fun i => e j i + b i)).choose) ?_)
    intro j
    rw [row_mul]
    exact (ih _).choose_spec

/-- All tensor powers, including the empty product, have exact matching
diagonal and partition bounds. -/
theorem MinimalNetwork.tight_power (h : MinimalNetwork R) (F : Type w) [Field F]
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i) (s : Finset J) (e : J -> I -> Nat)
    (n : Nat) :
    Exists fun d => TightDiagonal ((s.sum fun j => networkRow F R z (e j)) ^ n) d := by
  have k := tight_extra h F ne z s e n (fun _ => 0)
  have base : networkRow F R z (fun _ => 0) = 1 := by simp [networkRow]
  rwa [base, mul_one] at k

end Powers

private theorem choose_ratio {x y : Real} (hx : 0 <= x) (lt : x < y) :
    Exists fun d : Nat => Exists fun m : Nat =>
      And (d * x < (m : Real)) ((m : Real) < d * y) := by
  have e := Archimedean.arch (2 : Real) (sub_pos.mpr lt)
  let d := e.choose
  have hd : (2 : Real) <= d * (y-x) := by
    rw [<- nsmul_eq_mul]
    exact e.choose_spec
  let m := Nat.floor (d*x) + 1
  refine Exists.intro d (Exists.intro m ?_)
  have v := Nat.floor_le (mul_nonneg (Nat.cast_nonneg d) hx)
  unfold m
  rw [Nat.cast_add, Nat.cast_one]
  exact And.intro (Nat.lt_floor_add_one _) (by linarith only [hd, v])

private theorem eventually_gap {x y : Real} (hx : 0 <= x) (lt : x < y)
    (c : Real) (hc : 0 <= c) :
    Exists fun k : Nat => forall n : Nat, k <= n -> c * x^n < y^n := by
  have hy := hx.trans_lt lt
  have cp := add_pos_of_nonneg_of_pos hc zero_lt_one
  have e := exists_pow_lt_of_lt_one (div_pos zero_lt_one cp) ((div_lt_one hy).mpr lt)
  have init : c * x^e.choose < y^e.choose := by
    have h := mul_lt_mul_of_pos_right e.choose_spec cp
    have eq : (1 : Real) / (c+1) * (c+1) = 1 := ((div_eq_iff cp.ne').mp rfl).symm
    rw [eq] at h
    have p := mul_lt_mul_of_pos_right h (pow_pos hy e.choose)
    have v : x = x/y*y := (div_eq_iff hy.ne').mp rfl
    rw [mul_right_comm, <- mul_pow, <- v, one_mul, mul_comm] at p
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg hx _)).trans_lt p
  refine Exists.intro e.choose ?_
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact init
  | succ n _ ih =>
    rw [pow_succ, pow_succ, <- mul_assoc]
    exact (mul_le_mul_of_nonneg_left lt.le (mul_nonneg hc (pow_nonneg hx _))).trans_lt
      (mul_lt_mul_of_pos_right ih hy)

private theorem root_power {x : Real} (hx : 0 <= x) {n : Nat} (hn : 0 < n) :
    (x^n) ^ (1 / (n : Real)) = x := by
  have pos : 0 < (n : Real) := Nat.cast_pos.mpr hn
  rw [<- Real.rpow_natCast_mul hx, mul_one_div, div_self pos.ne', Real.rpow_one]

variable {A : Classes.{u, v, w} S F} {Q : Nat -> Nat}

private theorem scalar_gap (tight : forall n, TightDiagonal (A ^ n) (Q n))
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (best : forall g : RingHom (Classes.{u, v, w} S F) NNReal, Monotone g -> f A <= g A)
    {x : Real} (hx : 0 <= x) (lt : x < (f A : Real)) :
    Exists fun k : Nat => forall n : Nat, k <= n -> x^n < (Q n : Real) := by
  have t := choose_ratio hx lt
  let d := t.choose
  let m := t.choose_spec.choose
  have lo : d * x < (m : Real) := t.choose_spec.choose_spec.1
  have hi : (m : Real) < d * (f A : Real) := t.choose_spec.choose_spec.2
  have sep (g : RingHom (Classes.{u, v, w} S F) NNReal) (hg : Monotone g) :
      g (m : Classes.{u, v, w} S F) < g ((d : Classes.{u, v, w} S F) * A) := by
    rw [map_natCast, map_mul, map_natCast]
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_natCast]
    exact hi.trans_le (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (best g hg))
      (Nat.cast_nonneg _))
  have nz : Not ((d : Classes.{u, v, w} S F) * A = 0) := by
    intro e
    have fail := sep f hf
    rw [e, map_zero] at fail
    exact (not_lt_of_ge zero_le) fail
  have cmp := spectral_comparison nz sep
  let C := cmp.choose
  have gain := eventually_gap (mul_nonneg (Nat.cast_nonneg _) hx) lo C (Nat.cast_nonneg _)
  refine Exists.intro gain.choose ?_
  intro n hn
  have lim := cmp.choose_spec n
  rw [mul_pow, <- Nat.cast_pow, <- Nat.cast_pow, <- mul_assoc, <- Nat.cast_mul] at lim
  have bd := ((tight n).copies (C * d^n)).2.diagonal_le lim
  have bound : (m : Real)^n <= C * (d : Real)^n * Q n := by exact_mod_cast bd
  have small := (gain.choose_spec n hn).trans_le bound
  rw [mul_pow, <- mul_assoc] at small
  exact lt_of_mul_lt_mul_left small (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) _))

/-- If every power admits a matched partition cost, the nth roots
of its full diagonal sizes tend to the minimum ordinary point value. -/
theorem TightDiagonal.rate (tight : forall n, TightDiagonal (A ^ n) (Q n))
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (best : forall g : RingHom (Classes.{u, v, w} S F) NNReal, Monotone g -> f A <= g A) :
    Filter.Tendsto (fun n : Nat => (Q n : Real) ^ (1 / (n : Real)))
      Filter.atTop (nhds (f A : Real)) := by
  rw [tendsto_order]
  constructor
  next =>
    intro x lt
    apply Filter.eventually_atTop.mpr
    rcases lt_or_ge x 0 with neg | hx
    next =>
      exact Exists.intro 1 (fun n _ => neg.trans_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    next =>
      have e := scalar_gap tight f hf best hx lt
      refine Exists.intro (max 1 e.choose) ?_
      intro n hn
      have hn1 : 0 < n := (le_max_left _ _).trans hn
      have h := Real.rpow_lt_rpow (pow_nonneg hx n)
        (e.choose_spec _ ((le_max_right _ _).trans hn))
        (div_pos zero_lt_one (Nat.cast_pos.mpr hn1))
      rwa [root_power hx hn1] at h
  next =>
    intro x lt
    apply Filter.eventually_atTop.mpr
    refine Exists.intro 1 ?_
    intro n hn
    have h := NNReal.coe_le_coe.mpr (hf (tight n).1)
    rw [map_natCast, NNReal.coe_natCast, map_pow, NNReal.coe_pow] at h
    have le := Real.rpow_le_rpow (Nat.cast_nonneg _) h
      (div_nonneg zero_le_one (Nat.cast_nonneg n))
    exact (le.trans_eq (root_power (x := (f A : Real)) (f A).2 hn)).trans_lt lt

/-- Exact asymptotic subrank formula for a polynomial on a minimal
network. All powers use the same alphabets and the same minimizer.
Both the empty sum and constant words are allowed. -/
theorem MinimalNetwork.rate {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : I -> S -> Prop} (h : MinimalNetwork R) (F : Type w) [Field F]
    (ne : forall i, Exists (R i)) {K : I -> Type v} [forall i, Fintype (K i)]
    (z : (i : I) -> K i) {J : Type*} (s : Finset J) (e : J -> I -> Nat) :
    let B := s.sum fun j => networkRow F R z (e j)
    Exists fun Q : Nat -> Nat => And
      (forall n m : Nat, (m : Classes.{u, v, w} S F) <= B ^ n <-> m <= Q n)
      (Exists fun a => And (NetworkWeights a) (And
        (forall b, NetworkWeights b -> networkQuote K s e a <= networkQuote K s e b)
        (Filter.Tendsto (fun n : Nat => (Q n : Real) ^ (1 / (n : Real)))
          Filter.atTop (nhds (networkQuote K s e a))))) := by
  let B := s.sum fun j => networkRow F R z (e j)
  let P := h.tight_power F ne z s e
  let D := fun n => (P n).choose
  have t (n : Nat) : TightDiagonal (B ^ n) (D n) := (P n).choose_spec
  have e0 := h.minimum F ne z s e
  have opt := e0.choose_spec.2.2
  have cmp (g : RingHom (Classes.{u, v, w} S F) NNReal) (hg : Monotone g) :
      opt.choose B <= g B :=
    NNReal.coe_le_coe.mp (opt.choose_spec.2.1.le.trans (opt.choose_spec.2.2 g hg))
  refine Exists.intro D (And.intro (fun n m => (t n).iff_le m)
    (Exists.intro e0.choose (And.intro e0.choose_spec.1 (And.intro e0.choose_spec.2.1 ?_))))
  have limit := TightDiagonal.rate t opt.choose opt.choose_spec.1 cmp
  rw [<- opt.choose_spec.2.1]
  exact limit

end TensorGeometry.Classes

end
