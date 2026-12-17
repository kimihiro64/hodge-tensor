/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.RealPreordering
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Diagonal
import Mathlib.Basic.NNReal.Defs

/-!
# Existence of a common tensor spectral point

We use the nonlogarithmic definition of a spectral point in Section 3 of
OpenAI, Arithmetic tensor geometry (December 11, 2026). A single monotone
semiring homomorphism must satisfy all the constraints. The theorem below
characterizes this by a finite polynomial obstruction. Each coordinate
is bounded independently by the rank of the corresponding tensor.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open MvPolynomial

universe u v w

variable {S : Type u} {R : Type w} [Fintype S] [CommSemiring R]

/-- An equation that every spectral point satisfies, written with right side zero. -/
inductive SpectralEquation : MvPolynomial (Classes.{u, v, w} S R) Real -> Prop
  /-- The zero class has value zero. -/
  | zero : SpectralEquation (X 0)
  /-- The multiplicative unit has value one. -/
  | one : SpectralEquation (X 1 - 1)
  /-- Direct sums give addition. -/
  | add (a b : Classes.{u, v, w} S R) : SpectralEquation (X (a + b) - (X a + X b))
  /-- Grouped products give multiplication. -/
  | mul (a b : Classes.{u, v, w} S R) : SpectralEquation (X (a * b) - X a * X b)

variable [Nonempty S]

/-- The constraints on the whole semiring, together with prescribed inequalities.
    Each listed polynomial must evaluate to a nonnegative real number. -/
inductive SpectralConstraint (G : Set (MvPolynomial (Classes.{u, v, w} S R) Real)) :
    MvPolynomial (Classes.{u, v, w} S R) Real -> Prop
  /-- Values lie in the nonnegative reals. -/
  | lower (a) : SpectralConstraint G (X a)
  /-- Rank bounds even the coordinates absent from the prescribed family. -/
  | upper (a) : SpectralConstraint G (C (rank a : Real) - X a)
  /-- Every restriction is monotone. -/
  | order {a b} (h : a <= b) : SpectralConstraint G (X b - X a)
  /-- One sign of each defining equation. -/
  | pos {p} (h : SpectralEquation p) : SpectralConstraint G p
  /-- The reverse sign of each defining equation. -/
  | neg {p} (h : SpectralEquation p) : SpectralConstraint G (-p)
  /-- Any additional common requirement. -/
  | extra {p} (h : G p) : SpectralConstraint G p

variable {G : Set (MvPolynomial (Classes.{u, v, w} S R) Real)}

omit [Nonempty S] in
private theorem evalLaw (f : RingHom (Classes.{u, v, w} S R) NNReal)
    {p : MvPolynomial (Classes.{u, v, w} S R) Real} (h : SpectralEquation p) :
    eval (NNReal.toRealHom.comp f) p = 0 := by
  cases h <;> simp only [map_sub, map_add, map_mul, map_zero, map_one, eval_X, sub_self]

private theorem satisfies (f : RingHom (Classes.{u, v, w} S R) NNReal)
    (hf : Monotone f) (hg : forall p, G p -> 0 <= eval (NNReal.toRealHom.comp f) p)
    (p : MvPolynomial (Classes.{u, v, w} S R) Real) (h : SpectralConstraint G p) :
    0 <= eval (NNReal.toRealHom.comp f) p := by
  cases h with
  | lower a =>
    rw [eval_X]
    exact NNReal.coe_nonneg _
  | upper a =>
    rw [map_sub, eval_C, eval_X, sub_nonneg, <- NNReal.coe_natCast]
    exact NNReal.coe_le_coe.mpr (map_le_rank f hf a)
  | order h =>
    rw [map_sub, eval_X, eval_X, sub_nonneg]
    exact NNReal.coe_le_coe.mpr (hf h)
  | pos h => rw [evalLaw f h]
  | neg h => rw [map_neg, evalLaw f h, neg_zero]
  | extra h => exact hg _ h

/-- Exact joint feasibility with arbitrary additional polynomial requirements.
    A refutation uses a finite derivation of minus one from these constraints. -/
theorem exists_spectral_iff (G : Set (MvPolynomial (Classes.{u, v, w} S R) Real)) :
    (Exists fun f : RingHom (Classes.{u, v, w} S R) NNReal =>
      And (Monotone f) (forall p, G p -> 0 <= eval (NNReal.toRealHom.comp f) p)) <->
    Not (PositiveDerivation (SpectralConstraint G) (-1)) := by
  rw [<- exists_eval_iff_no_negative_one (G := SpectralConstraint G)
    (fun a => (rank a : Real)) (fun _ => Nat.cast_nonneg _)
    (fun a => .lower a) (fun a => .upper a)]
  constructor
  case mp =>
    intro h
    exact Exists.intro (NNReal.toRealHom.comp h.choose)
      (satisfies h.choose h.choose_spec.1 h.choose_spec.2)
  case mpr =>
    intro h
    let r := h.choose
    have hr : forall p, SpectralConstraint G p -> 0 <= eval r p := h.choose_spec
    have law {p} (hp : SpectralEquation p) : eval r p = 0 :=
      le_antisymm (neg_nonneg.mp (by rw [<- map_neg]; exact hr _ (.neg hp))) (hr _ (.pos hp))
    have hp (a) : 0 <= r a := by
      simpa only [eval_X] using hr _ (.lower a)
    let f : RingHom (Classes.{u, v, w} S R) NNReal :=
      { toFun := fun a => NNReal.mk (r a) (hp a)
        map_zero' := by
          apply NNReal.eq
          change r 0 = 0
          simpa only [eval_X] using law .zero
        map_one' := by
          apply NNReal.eq
          change r 1 = 1
          simpa only [map_sub, eval_X, map_one, sub_eq_zero] using law .one
        map_add' := by
          intro a b
          apply NNReal.eq
          change r (a + b) = r a + r b
          simpa only [map_sub, eval_X, map_add, sub_eq_zero] using law (.add a b)
        map_mul' := by
          intro a b
          apply NNReal.eq
          change r (a * b) = r a * r b
          simpa only [map_sub, eval_X, map_mul, sub_eq_zero] using law (.mul a b) }
    refine Exists.intro f (And.intro ?_ ?_)
    case refine_1 =>
      intro a b hab
      apply NNReal.coe_le_coe.mp
      change r a <= r b
      simpa only [map_sub, eval_X, sub_nonneg] using hr _ (.order hab)
    case refine_2 => exact fun p hg => hr p (.extra hg)

/-- In the absence of additional requirements the obstruction concerns
    existence itself, with the ordinary restriction order and algebraic laws. -/
theorem exists_point_iff :
    (Exists fun f : RingHom (Classes.{u, v, w} S R) NNReal => Monotone f) <->
    Not (PositiveDerivation
      (SpectralConstraint (S := S) (R := R)
        (fun _ : MvPolynomial (Classes.{u, v, w} S R) Real => False)) (-1)) := by
  refine Iff.trans ?_ (exists_spectral_iff
    (fun _ : MvPolynomial (Classes.{u, v, w} S R) Real => False))
  constructor
  case mp =>
    intro h
    exact Exists.intro h.choose (And.intro h.choose_spec (fun _ h => False.elim h))
  case mpr =>
    intro h
    exact Exists.intro h.choose h.choose_spec.1

/-- A binary full label under a product rules out simultaneous upper
    prices of one for its two factors. This gives the actual derivation. -/
theorem product_obstruction {a b : Classes.{u, v, w} S R} (h : 1 + 1 <= a * b)
    (ha : G (1 - X a)) (hb : G (1 - X b)) :
    PositiveDerivation (SpectralConstraint G) (-1) := by
  let D := PositiveDerivation (SpectralConstraint G)
  have lower : D (X (a * b) - X (1 + 1)) := .given _ (.order h)
  have prod : D (-(X (a * b) - X a * X b)) := .given _ (.neg (.mul a b))
  have plus : D (X (1 + 1) - (X 1 + X 1)) := .given _ (.pos (.add 1 1))
  have unit : D (X 1 - 1) := .given _ (.pos .one)
  have x : D (1 - X a) := .given _ (.extra ha)
  have y : D (1 - X b) := .given _ (.extra hb)
  have pos : D (X b) := .given _ (.lower b)
  have k := (((lower.sum prod).sum plus).sum (unit.sum unit)).sum ((x.product pos).sum y)
  convert k using 1
  ring1

/-- A derivation uses only a finite subset of the prescribed inequalities.
    Its dependence on the fixed semiring laws is left implicit. -/
theorem finite_requirements {p} (h : PositiveDerivation (SpectralConstraint G) p) :
    Exists fun H : Set (MvPolynomial (Classes.{u, v, w} S R) Real) =>
      And (Set.Finite H) (And (H <= G) (forall K, H <= K ->
        PositiveDerivation (SpectralConstraint K) p)) := by
  induction h with
  | given q hq =>
    cases hq with
    | extra k =>
      refine Exists.intro {q} (And.intro (Set.finite_singleton q)
        (And.intro (Set.singleton_subset_iff.mpr k) ?_))
      exact fun K hk => .given q (.extra (hk (Set.mem_singleton q)))
    | lower a =>
      exact Exists.intro {} (And.intro Set.finite_empty
        (And.intro (Set.empty_subset G) (fun _ _ => .given _ (.lower a))))
    | upper a =>
      exact Exists.intro {} (And.intro Set.finite_empty
        (And.intro (Set.empty_subset G) (fun _ _ => .given _ (.upper a))))
    | order k =>
      exact Exists.intro {} (And.intro Set.finite_empty
        (And.intro (Set.empty_subset G) (fun _ _ => .given _ (.order k))))
    | pos k =>
      exact Exists.intro {} (And.intro Set.finite_empty
        (And.intro (Set.empty_subset G) (fun _ _ => .given _ (.pos k))))
    | neg k =>
      exact Exists.intro {} (And.intro Set.finite_empty
        (And.intro (Set.empty_subset G) (fun _ _ => .given _ (.neg k))))
  | scalar r hr =>
    exact Exists.intro {} (And.intro Set.finite_empty
      (And.intro (Set.empty_subset G) (fun _ _ => .scalar r hr)))
  | square q =>
    exact Exists.intro {} (And.intro Set.finite_empty
      (And.intro (Set.empty_subset G) (fun _ _ => .square q)))
  | sum _ _ ha hb =>
    have a := ha.choose_spec
    have b := hb.choose_spec
    refine Exists.intro (Union.union ha.choose hb.choose)
      (And.intro (a.1.union b.1) (And.intro (Set.union_subset a.2.1 b.2.1) ?_))
    intro K hk
    exact .sum (a.2.2 K (le_trans Set.subset_union_left hk))
      (b.2.2 K (le_trans Set.subset_union_right hk))
  | product _ _ ha hb =>
    have a := ha.choose_spec
    have b := hb.choose_spec
    refine Exists.intro (Union.union ha.choose hb.choose)
      (And.intro (a.1.union b.1) (And.intro (Set.union_subset a.2.1 b.2.1) ?_))
    intro K hk
    exact .product (a.2.2 K (le_trans Set.subset_union_left hk))
      (b.2.2 K (le_trans Set.subset_union_right hk))

/-- Feasibility of every finite collection of prescribed inequalities gives a
    single spectral point satisfying them all. Each finite witness must already
    be a spectral point on the entire semiring. -/
theorem exists_of_finite (h : forall H : Set (MvPolynomial (Classes.{u, v, w} S R) Real),
    Set.Finite H -> H <= G ->
      Exists fun f : RingHom (Classes.{u, v, w} S R) NNReal =>
        And (Monotone f) (forall p, H p -> 0 <= eval (NNReal.toRealHom.comp f) p)) :
    Exists fun f : RingHom (Classes.{u, v, w} S R) NNReal =>
      And (Monotone f) (forall p, G p -> 0 <= eval (NNReal.toRealHom.comp f) p) := by
  apply (exists_spectral_iff G).mpr
  intro bad
  have t := finite_requirements bad
  have a := t.choose_spec
  exact (exists_spectral_iff t.choose).mp (h _ a.1 a.2.1) (a.2.2 t.choose le_rfl)

variable {J : Type*}

/-- One positive threshold for every gain test in a family. -/
def marginConstraints (G : Set (MvPolynomial (Classes.{u, v, w} S R) Real))
    (gain : J -> MvPolynomial (Classes.{u, v, w} S R) Real) (n : Nat) :
    Set (MvPolynomial (Classes.{u, v, w} S R) Real) :=
  fun p => Or (G p) (Exists fun j => p = gain j - C (1 / ((n : Real) + 1)))

/-- Uniform strict gain is equivalent to passing the joint test at one
    positive reciprocal threshold. The functional and threshold are both
    chosen before the member of the gain family. -/
theorem exists_uniform_gain_iff (G : Set (MvPolynomial (Classes.{u, v, w} S R) Real))
    (gain : J -> MvPolynomial (Classes.{u, v, w} S R) Real) :
    (Exists fun f : RingHom (Classes.{u, v, w} S R) NNReal =>
      And (Monotone f) (And (forall p, G p -> 0 <= eval (NNReal.toRealHom.comp f) p)
        (Exists fun d : Real => And (0 < d)
          (forall j, d <= eval (NNReal.toRealHom.comp f) (gain j))))) <->
    (Exists fun n : Nat =>
      Not (PositiveDerivation (SpectralConstraint (marginConstraints G gain n)) (-1))) := by
  constructor
  case mp =>
    intro h
    have k := h.choose_spec.2.2
    have hn := exists_nat_one_div_lt k.choose_spec.1
    refine Exists.intro hn.choose ((exists_spectral_iff _).mp
      (Exists.intro h.choose (And.intro h.choose_spec.1 ?_)))
    intro p hp
    rcases hp with hg | ht
    case inl => exact h.choose_spec.2.1 p hg
    case inr =>
      rw [ht.choose_spec, map_sub, eval_C, sub_nonneg]
      exact le_trans hn.choose_spec.le (k.choose_spec.2 _)
  case mpr =>
    intro h
    have k := (exists_spectral_iff _).mpr h.choose_spec
    have hk := k.choose_spec.2
    refine Exists.intro k.choose (And.intro k.choose_spec.1
      (And.intro (fun p hp => hk p (Or.inl hp))
        (Exists.intro (1 / ((h.choose : Real) + 1)) (And.intro ?_ ?_))))
    case refine_1 =>
      exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    case refine_2 =>
      intro j
      have he := hk (gain j - C (1 / ((h.choose : Real) + 1))) (Or.inr (Exists.intro j rfl))
      rwa [map_sub, eval_C, sub_nonneg] at he

end TensorGeometry.Classes

end
