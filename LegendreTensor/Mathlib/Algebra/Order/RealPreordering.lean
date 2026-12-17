/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring.Basic

/-!
# A finite obstruction to bounded systems of real polynomial inequalities

An arbitrary family of polynomial inequalities with a finite interval
for each variable has a simultaneous solution if and only if its generated
preordering excludes minus one. We use a maximal proper extension and
recover real values by taking cuts. Neither the index type nor the family
of inequalities needs to be finite. Each derivation is finite.
-/

set_option autoImplicit false

noncomputable section

namespace MvPolynomial

universe u

variable {I : Type u}

local notation "Poly" => MvPolynomial I Real

/-- Closure under the operations used in a polynomial certificate. -/
structure IsPreordering (P : Set Poly) : Prop where
  /-- All nonnegative real coefficients are allowed. -/
  scalars : forall r : Real, 0 <= r -> P (C r)
  /-- All squares are nonnegative. -/
  squares : forall t, P (t * t)
  /-- Sum two certificates. -/
  add : forall {x y}, P x -> P y -> P (x + y)
  /-- Multiply two certificates. -/
  mul : forall {x y}, P x -> P y -> P (x * y)

namespace IsPreordering

variable {P : Set (MvPolynomial I Real)}

private theorem zero (h : IsPreordering P) : P 0 := by
  simpa only [map_zero] using h.scalars 0 le_rfl

private theorem one (h : IsPreordering P) : P 1 := by
  simpa only [map_one] using h.scalars 1 zero_le_one

private def adjoin (P : Set Poly) (t : Poly) : Set Poly :=
  fun x => Exists fun a => Exists fun b => And (P a) (And (P b) (x = a + b * t))

private theorem subsetAdjoin (h : IsPreordering P) (t : Poly) :
    P <= adjoin P t := by
  intro x hx
  exact Exists.intro x (Exists.intro 0 (And.intro hx (And.intro h.zero (by simp))))

private theorem adjoinClosed (h : IsPreordering P) (t : Poly) :
    IsPreordering (adjoin P t) where
  scalars r hr := h.subsetAdjoin t (h.scalars r hr)
  squares x := h.subsetAdjoin t (h.squares x)
  add := by
    intro x y hx hy
    let a := hx.choose
    have ha := hx.choose_spec
    let b := ha.choose
    have hb := ha.choose_spec
    let c := hy.choose
    have hc := hy.choose_spec
    let d := hc.choose
    have hd := hc.choose_spec
    refine Exists.intro (a + c) (Exists.intro (b + d)
      (And.intro (h.add hb.1 hd.1) (And.intro (h.add hb.2.1 hd.2.1) ?_)))
    rw [hb.2.2, hd.2.2]
    ring1
  mul := by
    intro x y hx hy
    let a := hx.choose
    have ha := hx.choose_spec
    let b := ha.choose
    have hb := ha.choose_spec
    let c := hy.choose
    have hc := hy.choose_spec
    let d := hc.choose
    have hd := hc.choose_spec
    refine Exists.intro (a * c + b * d * (t * t)) (Exists.intro (a * d + b * c)
      (And.intro (h.add (h.mul hb.1 hd.1) (h.mul (h.mul hb.2.1 hd.2.1) (h.squares t)))
        (And.intro (h.add (h.mul hb.1 hd.2.1) (h.mul hb.2.1 hd.1)) ?_)))
    rw [hb.2.2, hd.2.2]
    ring1

private def proper (P : Set Poly) : Prop := And (IsPreordering P) (Not (P (-1)))

private theorem maximalSign (h : Maximal proper P) (t : Poly) :
    Or (P t) (P (-t)) := by
  have hp := h.prop.1
  have step (x : Poly) (hx : Not (P x)) : adjoin P x (-1) := by
    apply Classical.byContradiction
    intro hn
    have inc := h.le_of_ge (And.intro (hp.adjoinClosed x) hn) (hp.subsetAdjoin x)
    apply hx
    apply inc
    exact Exists.intro 0 (Exists.intro 1 (And.intro hp.zero (And.intro hp.one (by simp))))
  apply Classical.byContradiction
  intro hn
  let a := (step t (fun ht => hn (Or.inl ht))).choose
  have ha := (step t (fun ht => hn (Or.inl ht))).choose_spec
  let b := ha.choose
  have hb := ha.choose_spec
  let c := (step (-t) (fun ht => hn (Or.inr ht))).choose
  have hc := (step (-t) (fun ht => hn (Or.inr ht))).choose_spec
  let d := hc.choose
  have hd := hc.choose_spec
  have eq : -1 = a + c + a * c + b * d * (t * t) := by
    calc
      (-1 : Poly) = -1 + (1 + a) * (1 + c) - (1 + a) * (1 + c) := by ring1
      _ = _ := by
        have ea : 1 + a = -(b * t) := by
          rw [eq_neg_iff_add_eq_zero, add_assoc, <- hb.2.2]
          simp
        have ec : 1 + c = d * t := by
          have hh := hd.2.2
          rw [mul_neg, <- sub_eq_add_neg, eq_sub_iff_add_eq] at hh
          change -1 + d * t = c at hh
          rw [<- hh]
          ring1
        conv =>
          lhs
          rhs
          rw [ea, ec]
        ring1
  exact h.prop.2 (eq.symm.subst (hp.add (hp.add (hp.add hb.1 hd.1) (hp.mul hb.1 hd.1))
    (hp.mul (hp.mul hb.2.1 hd.2.1) (hp.squares t))))

private theorem maximalExtension (h : IsPreordering P) (hn : Not (P (-1))) :
    Exists fun Q => And (P <= Q) (Maximal proper Q) := by
  apply zorn_subset_nonempty proper _ P (And.intro h hn)
  intro c hc chain ne
  have combine {x y : Poly} (hx : Set.sUnion c x) (hy : Set.sUnion c y) :
      Exists fun A => And (c A) (And (A x) (A y)) := by
    have l := Set.mem_sUnion.mp hx
    have r := Set.mem_sUnion.mp hy
    have k := chain.directedOn _ l.choose_spec.1 _ r.choose_spec.1
    exact Exists.intro k.choose (And.intro k.choose_spec.1
      (And.intro (k.choose_spec.2.1 l.choose_spec.2) (k.choose_spec.2.2 r.choose_spec.2)))
  have mem := ne.choose_spec
  have good : proper ne.choose := hc mem
  have inc := Set.subset_sUnion_of_mem mem
  refine Exists.intro (Set.sUnion c) (And.intro (And.intro ?_ ?_) ?_)
  case refine_1 =>
    constructor
    case scalars => exact fun r hr => inc (good.1.scalars r hr)
    case squares => exact fun x => inc (good.1.squares x)
    case add =>
      intro x y hx hy
      have k := combine hx hy
      exact Set.subset_sUnion_of_mem k.choose_spec.1
        ((hc k.choose_spec.1).1.add k.choose_spec.2.1 k.choose_spec.2.2)
    case mul =>
      intro x y hx hy
      have k := combine hx hy
      exact Set.subset_sUnion_of_mem k.choose_spec.1
        ((hc k.choose_spec.1).1.mul k.choose_spec.2.1 k.choose_spec.2.2)
  case refine_2 =>
    intro bad
    have k := Set.mem_sUnion.mp bad
    exact (hc k.choose_spec.1).2 k.choose_spec.2
  case refine_3 => exact fun _ hk => Set.subset_sUnion_of_mem hk

private theorem scale (h : proper P) {r : Real} (hr : P (C r)) : 0 <= r := by
  apply Classical.byContradiction
  intro hn
  have hp := neg_pos.mpr (lt_of_not_ge hn)
  have he : 1 = 1 / (-r) * (-r) := (div_eq_iff hp.ne').mp rfl
  have eq : 1 / (-r) * r = -1 := by
    rw [mul_neg] at he
    simpa only [neg_neg] using congrArg Neg.neg he.symm
  have hc := h.1.mul (h.1.scalars _ (div_pos zero_lt_one hp).le) hr
  rw [<- map_mul, eq, map_neg, map_one] at hc
  exact h.2 hc

private def small (P : Set Poly) (x : Poly) : Prop :=
  forall e : Real, 0 < e -> And (P (C e + x)) (P (C e - x))

private theorem smallAdd (h : IsPreordering P) {x y : Poly} (a : small P x) (b : small P y) :
    small P (x + y) := by
  intro e he
  have ha := a _ (half_pos he)
  have hb := b _ (half_pos he)
  have heq : (C (e / 2) : Poly) + C (e / 2) = C e := by rw [<- map_add, add_halves]
  constructor
  case left =>
    rw [<- heq, add_add_add_comm]
    exact h.add ha.1 hb.1
  case right =>
    rw [<- heq, add_sub_add_comm]
    exact h.add ha.2 hb.2

private theorem smallNeg {x : Poly} (a : small P x) : small P (-x) := by
  intro e he
  rw [<- sub_eq_add_neg, sub_neg_eq_add]
  exact (a e he).symm

private theorem smallMul (h : IsPreordering P) {x y : Poly} {b : Real}
    (a : small P x) (l : P y) (u : P (C b - y)) (hb : 0 <= b) :
    small P (x * y) := by
  intro e he
  let d := e / (b + 1)
  have hpos := add_pos_of_nonneg_of_pos hb zero_lt_one
  have hd : 0 < d := div_pos he hpos
  have eq : e = d * (b + 1) := (div_eq_iff hpos.ne').mp rfl
  have eq' : (C e : Poly) = C d * (C b + 1) := by
    exact (congrArg C eq).trans (by rw [map_mul, map_add, map_one])
  have h0 := h.scalars _ hd.le
  have hu := h.add (h.mul h0 u) h0
  have hp := h.add (h.mul (a d hd).1 l) hu
  have hn := h.add (h.mul (a d hd).2 l) hu
  rw [eq']
  constructor
  case left =>
    convert hp using 1
    ring1
  case right =>
    convert hn using 1
    ring1

private theorem smallScalar (h : IsPreordering P) {x : Poly} (a : small P x) (c : Real) :
    small P (x * C c) := by
  have pos (r : Real) (hr : 0 <= r) : small P (x * C r) :=
    h.smallMul a (h.scalars r hr) (by rw [sub_self]; exact h.zero) hr
  rcases le_total 0 c with hc | hc
  case inl => exact pos c hc
  case inr =>
    have hn := smallNeg (pos (-c) (neg_nonneg.mpr hc))
    simpa only [map_neg, mul_neg, neg_neg] using hn

private theorem closeToReal (h : Maximal proper P) {x : Poly} {b : Real}
    (lo : P x) (hi : P (C b - x)) : Exists fun r : Real => small P (x - C r) := by
  let L : Set Real := fun c => P (x - C c)
  have hl : L 0 := by
    change P (x - C 0)
    rwa [map_zero, sub_zero]
  have hu : BddAbove L := by
    refine Exists.intro b ?_
    intro c hc
    apply sub_nonneg.mp
    apply scale h.prop
    rw [map_sub, <- sub_add_sub_cancel (C b) x (C c)]
    exact h.prop.1.add hi hc
  let r := sSup L
  refine Exists.intro r ?_
  intro e he
  have hq := h.prop.1
  have hne : L.Nonempty := Exists.intro 0 hl
  constructor
  case left =>
    have hc := exists_lt_of_lt_csSup hne (show r - e < sSup L from sub_lt_self r he)
    have hd := hq.scalars _ (sub_nonneg.mpr hc.choose_spec.2.le)
    have hs := hq.add (show P (x - C hc.choose) from hc.choose_spec.1) hd
    rw [map_sub, map_sub] at hs
    convert hs using 1
    ring1
  case right =>
    rcases maximalSign h (x - C (r + e)) with ha | ha
    case inl =>
      have hlr : r + e <= r := le_csSup hu ha
      exact False.elim ((lt_add_of_pos_right r he).not_ge hlr)
    case inr =>
      rw [map_add] at ha
      convert ha using 1
      ring1

private theorem smallEval (h : IsPreordering P) {b r : I -> Real}
    (hb : forall i, 0 <= b i) (lo : forall i, P (X i)) (hi : forall i, P (C (b i) - X i))
    (hr : forall i, small P (X i - C (r i))) (p : Poly) :
    small P (p - C (eval r p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C, sub_self]
    intro e he
    rw [add_zero, sub_zero]
    exact And.intro (h.scalars _ he.le) (h.scalars _ he.le)
  | add p q hp hq =>
    rw [eval_add, map_add, add_sub_add_comm]
    exact h.smallAdd hp hq
  | mul_X p i hp =>
    rw [eval_mul, eval_X, map_mul]
    have k := h.smallAdd (h.smallMul hp (lo i) (hi i) (hb i))
      (h.smallScalar (hr i) (eval r p))
    convert k using 1
    ring1

private theorem smallLower (h : proper P) {p : Poly} {r : Real}
    (hp : P p) (k : small P (p - C r)) : 0 <= r := by
  apply Classical.byContradiction
  intro hn
  have hneg := lt_of_not_ge hn
  have hu := h.1.add hp (k _ (half_pos (neg_pos.mpr hneg))).2
  have hc : P (C (-r / 2 + r)) := by
    rw [map_add]
    convert hu using 1
    ring1
  have heq : -r / 2 + r = r / 2 := by ring1
  rw [heq] at hc
  exact (div_neg_of_neg_of_pos hneg zero_lt_two).not_ge (scale h hc)

/-- Every proper preordering bounding the variables admits a common nonnegative
    evaluation, even with infinitely many variables and requirements. -/
theorem exists_eval (h : IsPreordering P) (hn : Not (P (-1))) (b : I -> Real)
    (hb : forall i, 0 <= b i) (lo : forall i, P (X i)) (hi : forall i, P (C (b i) - X i)) :
    Exists fun r : I -> Real => forall p, P p -> 0 <= eval r p := by
  have ext := h.maximalExtension hn
  have inc := ext.choose_spec.1
  have hm := ext.choose_spec.2
  have he (i : I) := closeToReal hm (inc (lo i)) (inc (hi i))
  let r := fun i => (he i).choose
  have hr : forall i, small ext.choose (X i - C (r i)) := fun i => (he i).choose_spec
  refine Exists.intro r ?_
  intro p hp
  exact smallLower hm.prop (inc hp)
    (hm.prop.1.smallEval hb (fun i => inc (lo i)) (fun i => inc (hi i)) hr p)

end IsPreordering

/-- A finite derivation of nonnegativity from a family of required inequalities. -/
inductive PositiveDerivation (G : Set Poly) : Poly -> Prop
  /-- Start with one of the required inequalities. -/
  | given (p : Poly) (h : G p) : PositiveDerivation G p
  /-- Use a nonnegative real coefficient. -/
  | scalar (r : Real) (h : 0 <= r) : PositiveDerivation G (C r)
  /-- Use the square of any polynomial. -/
  | square (p : Poly) : PositiveDerivation G (p * p)
  /-- Add two derived inequalities. -/
  | sum {p q : Poly} (h : PositiveDerivation G p) (k : PositiveDerivation G q) :
      PositiveDerivation G (p + q)
  /-- Multiply two derived inequalities. -/
  | product {p q : Poly} (h : PositiveDerivation G p) (k : PositiveDerivation G q) :
      PositiveDerivation G (p * q)

variable {G : Set (MvPolynomial I Real)}

/-- Every such derivation is sound at any simultaneous solution. -/
theorem PositiveDerivation.sound {p : Poly} (h : PositiveDerivation G p)
    {r : I -> Real} (hr : forall q, G q -> 0 <= eval r q) : 0 <= eval r p := by
  induction h with
  | given q hq => exact hr q hq
  | scalar x hx => rwa [eval_C]
  | square q =>
    rw [eval_mul]
    exact mul_self_nonneg _
  | sum _ _ ha hb =>
    rw [eval_add]
    exact add_nonneg ha hb
  | product _ _ ha hb =>
    rw [eval_mul]
    exact mul_nonneg ha hb

/-- For bounded nonnegative variables, a common real solution exists exactly
    when no finite derivation gives minus one. The bounds may depend on the variable. -/
theorem exists_eval_iff_no_negative_one (b : I -> Real) (hb : forall i, 0 <= b i)
    (lo : forall i, G (X i)) (hi : forall i, G (C (b i) - X i)) :
    (Exists fun r : I -> Real => forall p, G p -> 0 <= eval r p) <->
      Not (PositiveDerivation G (-1)) := by
  constructor
  case mp =>
    intro hx hn
    have h := hn.sound hx.choose_spec
    rw [map_neg, map_one] at h
    exact (neg_lt_zero.mpr zero_lt_one).not_ge h
  case mpr =>
    intro hn
    have hp : IsPreordering (I := I) (PositiveDerivation G) :=
      { scalars := PositiveDerivation.scalar
        squares := PositiveDerivation.square
        add := PositiveDerivation.sum
        mul := PositiveDerivation.product }
    have h := hp.exists_eval hn b hb (fun i => .given _ (lo i)) (fun i => .given _ (hi i))
    exact Exists.intro h.choose (fun p hq => h.choose_spec p (.given p hq))

end MvPolynomial

end
