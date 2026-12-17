/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.WordPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedSlices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence

/-!
# One common spectral point from site prices

For each word in the inputs, a different site may certify a low
flattening rank. Local annihilators turn these separate bounds into
a bound for every natural polynomial. This supplies a single spectral
point for all the original prices, even for an infinite input family.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} {F : Type w} [Fintype S] [Field F] [Nontrivial S] {I : Type*}

/-- The spectral point defined by the cut isolating one specified site. -/
def sitePoint (s : S) : RingHom (Classes.{u, v, w} S F) NNReal :=
  cutPoint (fun t => t = s) (Nonempty.intro (Subtype.mk s rfl))
    (by
      have e := exists_ne s
      exact Nonempty.intro (Subtype.mk e.choose e.choose_spec))

/-- The value at a singleton cut is the ordinary flattening rank. -/
theorem sitePoint_apply (s : S) (a : Classes.{u, v, w} S F) :
    sitePoint s a = (cutRank (fun t => t = s) a : NNReal) := rfl

/-- Single-site rank respects restriction. -/
theorem sitePoint_mono (s : S) :
    Monotone (sitePoint.{u, v, w} (F := F) s) :=
  fun _ _ h => Nat.cast_le.mpr (cutRank_mono _ h)

variable {X : I -> Classes.{u, v, w} S F} {p : I -> NNReal}

private inductive Expanded (X : I -> Classes.{u, v, w} S F) (p : I -> NNReal) :
    Classes.{u, v, w} S F -> Real -> Prop
  | term (k : Nat) (l : List I) :
      Expanded X p ((k : Classes.{u, v, w} S F) * (l.map X).prod)
        ((k : Real) * ((l.map p).prod : Real))
  | add {a b x y} : Expanded X p a x -> Expanded X p b y -> Expanded X p (a+b) (x+y)

omit [Nontrivial S] in
private theorem expand_mul {a b x y} (h : Expanded X p a x) (e : Expanded X p b y) :
    Expanded X p (a*b) (x*y) := by
  induction h with
  | add _ _ i j =>
    rw [add_mul, add_mul]
    exact .add i j
  | term k l =>
    induction e with
    | add _ _ i j =>
      rw [mul_add, mul_add]
      exact .add i j
    | term m d =>
      have t := Expanded.term (X := X) (p := p) (k*m) (l ++ d)
      rw [Nat.cast_mul, List.map_append, List.prod_append, Nat.cast_mul, List.map_append,
        List.prod_append, NNReal.coe_mul] at t
      rw [mul_mul_mul_comm (k : Classes.{u, v, w} S F), mul_mul_mul_comm (k : Real)]
      exact t

omit [Nontrivial S] in
private theorem expand_price {a w}
    (e : SemiringComparison.Priced X (fun i => (p i : Real)) a w) : Expanded X p a w := by
  induction e with
  | nat k => simpa using Expanded.term (X := X) (p := p) k []
  | input i => simpa using Expanded.term (X := X) (p := p) 1 [i]
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact expand_mul i j

private theorem bound_terms
    (test : forall l : List I, Exists fun s : S =>
      sitePoint s (l.map X).prod <= (l.map p).prod)
    {a w} (e : Expanded X p a w) :
    Exists fun d : Nat => And (SliceBound a d) ((d : Real) <= w) := by
  induction e with
  | add _ _ i j =>
    refine Exists.intro _ (And.intro (i.choose_spec.1.add j.choose_spec.1) ?_)
    rw [Nat.cast_add]
    exact add_le_add i.choose_spec.2 j.choose_spec.2
  | term k l =>
    have q := test l
    let s := q.choose
    have h := mul_le_mul' (le_refl (k : NNReal)) q.choose_spec
    have t : sitePoint s ((k : Classes.{u, v, w} S F) * (l.map X).prod) <=
        (k : NNReal) * (l.map p).prod := by
      rw [map_mul, map_natCast]
      exact h
    have u := NNReal.coe_le_coe.mpr t
    rw [sitePoint_apply, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast] at u
    exact Exists.intro _ (And.intro (sliceBound_cut s _) u)

/-- Each word can use its own site. A single spectral point then realizes
    all the original upper prices simultaneously. -/
theorem exists_of_site_test
    (test : forall l : List I, Exists fun s : S =>
      sitePoint s (l.map X).prod <= (l.map p).prod) :
    Exists fun t : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone t) (forall i, t (X i) <= p i) := by
  let r : Set (Prod (Classes.{u, v, w} S F) (Classes.{u, v, w} S F)) :=
    fun z => z.1 <= z.2
  have e := (SemiringComparison.exists_prices_iff_polynomials (r := r) (X := X)
    (p := fun i => (p i : Real)) (fun _ => le_rfl) (fun a b => le_trans a b) zero_le_class
    (fun a _ => addMono a le_rfl) (fun a _ => mulMono a le_rfl) exists_nat_ge
    (fun _ => NNReal.coe_nonneg _)).mpr (by
      intro a w e d le
      have b := (bound_terms test (expand_price e)).choose_spec
      exact (Nat.cast_le.mpr (b.1.diagonal_le le)).trans b.2)
  let t : RingHom (Classes.{u, v, w} S F) NNReal :=
    { toFun := fun a => NNReal.mk (e.choose a) (e.choose_spec.1 a)
      map_zero' := NNReal.eq (map_zero e.choose)
      map_one' := NNReal.eq (map_one e.choose)
      map_add' := fun a b => NNReal.eq (map_add e.choose a b)
      map_mul' := fun a b => NNReal.eq (map_mul e.choose a b) }
  exact Exists.intro t (And.intro (fun _ _ h => NNReal.coe_le_coe.mp (e.choose_spec.2.1 _ _ h))
    (fun i => NNReal.coe_le_coe.mp (e.choose_spec.2.2 i)))

private theorem small_factor (v : S -> NNReal) (q : NNReal) (k : S -> Nat)
    (pos : 0 < Finset.univ.sum k)
    (b : Finset.univ.prod (fun s => v s ^ k s) <= q ^ Finset.univ.sum k) :
    Exists fun s => v s <= q := by
  have e := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let j := e.choose
  refine Exists.intro j (le_of_not_gt ?_)
  intro lt
  have strict (d : Nat) (hd : 0 < d) : q ^ d < v j ^ d := by
    cases d
    case zero => exact (Nat.lt_irrefl _ hd).elim
    case succ n =>
      rw [pow_succ, pow_succ]
      have u := mul_le_mul' (pow_le_pow_left' lt.le n) (le_refl q)
      exact u.trans_lt (mul_lt_mul_of_pos_left lt (pow_pos (zero_le.trans_lt lt) _))
  have lo := strict _ pos
  rw [<- Finset.prod_pow_eq_pow_sum Finset.univ k (v j)] at lo
  exact lo.not_ge ((Finset.prod_le_prod
    (fun i hi => pow_le_pow_left' (e.choose_spec.2 i hi) (k i))).trans b)

/-- A single set of nonnegative integral weights on the sites prices
    every tensor simultaneously. The common denominator is their sum.
    Zero individual weights and zero upper prices are allowed. -/
theorem exists_site_interpolation (k : S -> Nat) (pos : 0 < Finset.univ.sum k)
    (pay : forall i, Finset.univ.prod (fun s => sitePoint s (X i) ^ k s)
      <= p i ^ Finset.univ.sum k) :
    Exists fun t : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone t) (forall i, t (X i) <= p i) := by
  apply exists_of_site_test
  intro l
  refine small_factor (fun s => sitePoint s (l.map X).prod) _ k pos ?_
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, mul_pow, Finset.prod_mul_distrib]
    exact mul_le_mul' (pay i) ih

end TensorGeometry.Classes

end
