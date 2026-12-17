/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectralComparison
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectrumCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
# Lifting joint spectral evaluations

A character on the ground semiring lifts along a semiring map into
tensor classes precisely when it respects all strict comparisons on
the image. Compactness reduces a failure of simultaneous lifting to
one pair of ground elements. This isolates the descent problem in the
scalar extension assertion of Arithmetic tensor geometry, Proposition 3.1.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes

universe u v w t

variable {A : Type t} [CommSemiring A]

private theorem distinguish {f g : RingHom A NNReal} (ne : Not (g = f)) :
    Exists fun x : A => Exists fun y : A =>
      And (((f x : Real) - f y) ^ 2 <= 1) (4 < ((g x : Real) - g y) ^ 2) := by
  have hx : Exists fun x => Not (g x = f x) := by
    apply Classical.byContradiction
    intro h
    exact ne (RingHom.ext (fun x => Classical.byContradiction
      (fun bad => h (Exists.intro x bad))))
  let z := hx.choose
  let a := (f z : Real)
  let b := (g z : Real)
  have d : Not (b = a) := fun he => hx.choose_spec (NNReal.eq he)
  have big := Archimedean.arch 4 (abs_pos.mpr (sub_ne_zero.mpr d))
  let n := big.choose
  let m := Nat.floor (n * a)
  have an : 0 <= a := (f z).2
  have mn : (m : Real) <= n * a := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) an)
  have nm : n * a < m + 1 := Nat.lt_floor_add_one _
  have small : |n * a - m| <= 1 := abs_le.mpr (by constructor <;> linarith)
  have far : 4 <= |n * b - n * a| := by
    rw [<- mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [<- nsmul_eq_mul]
    exact big.choose_spec
  have tri := abs_sub_le (n * b) (m : Real) (n * a)
  rw [abs_sub_comm (m : Real)] at tri
  have gap : 2 < |n * b - m| := by linarith
  refine Exists.intro ((n : A) * z) (Exists.intro (m : A) ?_)
  simp only [map_mul, map_natCast, NNReal.coe_mul, NNReal.coe_natCast]
  change And ((n * a - m) ^ 2 <= 1) (4 < (n * b - m) ^ 2)
  constructor
  case left =>
    have h := sq_le_sq.mpr (show |n * a - m| <= |(1 : Real)| by simpa using small)
    simpa using h
  case right =>
    have h := sq_lt_sq.mpr (show |(2 : Real)| < |n * b - m| by
      rw [abs_of_pos (by linarith : (0 : Real) < 2)]
      exact gap)
    linarith

private def amplify (x y : A) : Nat -> Prod A A
  | 0 => (1, 0)
  | n+1 =>
    let p := amplify x y n
    (p.1 * x + p.2 * y, p.2 * x + p.1 * y)

private theorem amplify_eval (f : RingHom A NNReal) (x y : A) (n : Nat) :
    (f (amplify x y n).1 : Real) - f (amplify x y n).2 = ((f x : Real) - f y) ^ n := by
  induction n with
  | zero => simp [amplify]
  | succ n ih =>
    rw [pow_succ, <- ih]
    simp only [amplify, map_add, map_mul, NNReal.coe_add, NNReal.coe_mul]
    ring

private theorem compare_pow {x y : Real} (hx : 0 <= x) (h : x <= y) (n : Nat) :
    x ^ n <= y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih h hx (pow_nonneg (hx.trans h) _)

private theorem collect {I : Type*} (p : I -> A) (q : I -> A)
    (s : Finset I) (k : Nat) :
    Exists fun x : A => Exists fun y : A => forall g : RingHom A NNReal,
      (g x : Real) - g y =
        s.sum (fun i => (((g (p i) : Real) - g (q i)) ^ 2) ^ k) - (s.card + 1 : Real) := by
  let u := fun i => amplify (p i) (q i) (2 * k)
  refine Exists.intro (s.sum (fun i => (u i).1))
    (Exists.intro (s.sum (fun i => (u i).2) + (s.card : A) + 1) ?_)
  intro g
  simp only [map_add, map_natCast, map_one, map_sum, NNReal.coe_add, NNReal.coe_sum,
    NNReal.coe_natCast, NNReal.coe_one]
  rw [add_assoc, <- sub_sub, <- Finset.sum_sub_distrib]
  apply congrArg (fun z => z - (s.card + 1 : Real))
  apply Finset.sum_congr rfl
  intro i _
  rw [<- pow_mul]
  exact amplify_eval g _ _ _

variable {S : Type u} {R : Type w} [Fintype S] [CommSemiring R] [Nonempty S]

/-- If no point realizes all the prescribed values, one pair of
    ground elements separates them strictly from every image point. -/
theorem separate_lift (e : RingHom A (Classes.{u, v, w} S R)) (f : RingHom A NNReal)
    (bad : Not (Exists fun g : RingHom (Classes.{u, v, w} S R) NNReal =>
      And (Monotone g) (g.comp e = f))) :
    Exists fun x : A => Exists fun y : A => And (f y < f x)
      (forall g : RingHom (Classes.{u, v, w} S R) NNReal, Monotone g -> g (e x) < g (e y)) := by
  let I := Subtype (fun r : Prod A A => ((f r.1 : Real) - f r.2) ^ 2 <= 1)
  let p := fun i : I => i.val.1
  let q := fun i : I => i.val.2
  let B := Classes.{u, v, w} S R
  let U : I -> Set (B -> NNReal) :=
    fun i g => 4 < ((g (e (p i)) : Real) - g (e (q i))) ^ 2
  have ev (a : A) : Continuous (fun g : B -> NNReal => (g (e a) : Real)) :=
    NNReal.continuous_coe.comp (continuous_apply _)
  have ho (i : I) : IsOpen (U i) :=
    isOpen_lt continuous_const (((ev (p i)).sub (ev (q i))).pow 2)
  have cov : Set.Subset (spectralPoints.{u, v, w} S R) (Set.iUnion U) := by
    intro g hg
    have ne : Not (hg.choose.comp e = f) :=
      fun h => bad (Exists.intro hg.choose (And.intro hg.choose_spec.1 h))
    have z := distinguish ne
    let i : I := Subtype.mk (z.choose, z.choose_spec.choose) z.choose_spec.choose_spec.1
    rw [hg.choose_spec.2]
    exact Set.mem_iUnion.mpr (Exists.intro i z.choose_spec.choose_spec.2)
  have hit := isCompact_spectralPoints.elim_finite_subcover U ho cov
  let s := hit.choose
  have large := pow_unbounded_of_one_lt (s.card + 1 : Real) (by linarith : (1 : Real) < 4)
  let k := large.choose
  have c := collect p q s k
  have negative : (f c.choose : Real) - f c.choose_spec.choose < 0 := by
    have small (i : I) (_ : Membership.mem s i) :
        (((f (p i) : Real) - f (q i)) ^ 2) ^ k <= 1 := by
      simpa only [one_pow] using compare_pow (sq_nonneg _) i.property k
    have b := s.sum_le_card_nsmul _ _ small
    rw [nsmul_eq_mul, mul_one] at b
    rw [c.choose_spec.choose_spec f]
    exact sub_neg.mpr (lt_of_le_of_lt b (lt_add_of_pos_right _ zero_lt_one))
  have positive : forall g : RingHom B NNReal, Monotone g ->
      0 < (g (e c.choose) : Real) - g (e c.choose_spec.choose) := by
    intro g hg
    have h := Set.mem_iUnion.mp (hit.choose_spec (Exists.intro g (And.intro hg rfl)))
    have j := Set.mem_iUnion.mp h.choose_spec
    let D := fun i : I => ((g (e (p i)) : Real) - g (e (q i))) ^ 2
    have d : 4 < D h.choose := j.choose_spec
    have lim : (s.card + 1 : Real) < s.sum (fun i => D i ^ k) :=
      lt_of_lt_of_le large.choose_spec ((compare_pow (by linarith) d.le k).trans
        (Finset.single_le_sum (s := s) (f := fun i => D i ^ k)
          (fun i _ => pow_nonneg (sq_nonneg _) k) j.choose))
    change 0 < ((g.comp e) c.choose : Real) - (g.comp e) c.choose_spec.choose
    rw [c.choose_spec.choose_spec (g.comp e)]
    exact sub_pos.mpr lim
  exact Exists.intro c.choose_spec.choose (Exists.intro c.choose
    (And.intro (NNReal.coe_lt_coe.mp (sub_neg.mp negative))
      (fun g hg => NNReal.coe_lt_coe.mp (sub_pos.mp (positive g hg)))))

/-- A single common point extending f exists exactly when f respects
    every single restriction induced by e. Neither injectivity of e
    nor a bound on the number of prescribed values is required. -/
theorem lift_iff_mono (e : RingHom A (Classes.{u, v, w} S R)) (f : RingHom A NNReal) :
    (Exists fun g : RingHom (Classes.{u, v, w} S R) NNReal =>
      And (Monotone g) (g.comp e = f)) <->
    forall x y : A, e x <= e y -> f x <= f y := by
  constructor
  case mp =>
    intro h x y le
    rw [<- h.choose_spec.2]
    exact h.choose_spec.1 le
  case mpr =>
    intro h
    apply Classical.byContradiction
    intro bad
    have z := separate_lift e f bad
    let x := z.choose
    let y := z.choose_spec.choose
    have lt : f y < f x := z.choose_spec.choose_spec.1
    have one : 1 <= e (y + 1) := by
      rw [map_add, map_one]
      simpa only [zero_add] using addMono (zero_le_class (e y)) (le_refl 1)
    have strict (g : RingHom (Classes.{u, v, w} S R) NNReal) (hg : Monotone g) :
        g (e (x + 1)) < g (e (y + 1)) := by
      simp only [map_add, map_one]
      exact add_lt_add_left (z.choose_spec.choose_spec.2 g hg) _
    have c := spectral_comparison_of_one_le one strict
    have bound (n : Nat) :
        ((f x : Real) + 1) ^ n <= (c.choose : Real) * ((f y : Real) + 1) ^ n := by
      have m : f ((x + 1) ^ n) <= f ((c.choose : A) * (y + 1) ^ n) :=
        h _ _ (by rw [map_mul, map_pow, map_pow, map_natCast]; exact c.choose_spec n)
      have u := NNReal.coe_le_coe.mpr m
      simpa only [map_mul, map_pow, map_natCast, map_add, map_one, NNReal.coe_add,
        NNReal.coe_one, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_mul] using u
    have pos := add_pos_of_nonneg_of_pos (f y).2 zero_lt_one
    have big := pow_unbounded_of_one_lt (c.choose : Real)
      ((one_lt_div pos).mpr (add_lt_add_left (NNReal.coe_lt_coe.mpr lt) 1))
    have large := big.choose_spec
    rw [div_pow] at large
    have d := pow_pos pos big.choose
    have m := mul_lt_mul_of_pos_right large d
    have eq : ((f x : Real) + 1) ^ big.choose =
        ((f x : Real) + 1) ^ big.choose / ((f y : Real) + 1) ^ big.choose *
          ((f y : Real) + 1) ^ big.choose := (div_eq_iff d.ne').mp rfl
    exact m.not_ge (eq.ge.trans (bound _))

end TensorGeometry.Classes
