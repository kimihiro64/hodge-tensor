/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.WordPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelNetwork
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionDiagonal
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedCut

/-!
# Simultaneous upper prices from any finite family of proper cuts

A single spectral point lies below the weighted geometric mean of
the flattening ranks on every nonzero tensor. The cuts need not
share a separated pair, and the weights can be arbitrary nonnegative
real numbers of positive sum. The proof chooses a cut independently
for each monomial, then applies the diagonal bound to their sum.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

open Classes

universe u v z

variable {S : Type u} {T : Type*} {F : Type z} [Field F] [Fintype S]
    {c : T -> S -> Prop} {w : T -> Real}

private def value (hc : Proper c) (i : T) : RingHom (Classes.{u, v, z} S F) Real :=
  NNReal.toRealHom.comp (cutPoint (c i) (hc i).1 (hc i).2)

private theorem value_eq (hc : Proper c) (i : T) (a : Classes.{u, v, z} S F) :
    value hc i a = (cutRank (c i) a : Real) := NNReal.coe_natCast _

private theorem value_nonneg (hc : Proper c) (i : T) (a : Classes.{u, v, z} S F) :
    0 <= value hc i a := by
  rw [value_eq]
  exact Nat.cast_nonneg _

variable [Fintype T]

private def charge (hc : Proper c) (w : T -> Real) (a : Classes.{u, v, z} S F) : Real :=
  Finset.univ.sum fun i => w i * Real.log (value hc i a)

private inductive Paid (hc : Proper c) (w : T -> Real) :
    Classes.{u, v, z} S F -> Real -> Prop
  | atom {a x} : 0 <= x ->
      ((forall i, 0 < value hc i a) ->
        And (0 < x) (charge hc w a <= Finset.univ.sum w * Real.log x)) ->
      Paid hc w a x
  | add {a b x y} : Paid hc w a x -> Paid hc w b y -> Paid hc w (a+b) (x+y)

variable {hc : Proper c}

private theorem Paid.mul {a b : Classes.{u, v, z} S F} {x y : Real}
    (h : Paid hc w a x) (k : Paid hc w b y) : Paid hc w (a*b) (x*y) := by
  induction h with
  | add _ _ ih jh =>
    rw [add_mul, add_mul]
    exact .add ih jh
  | @atom a x hx ha =>
    induction k with
    | add _ _ ih jh =>
      rw [mul_add, mul_add]
      exact .add ih jh
    | @atom b y hy hb =>
      refine .atom (mul_nonneg hx hy) (fun h => ?_)
      have l (i : T) : 0 < value hc i a := by
        refine lt_of_le_of_ne (value_nonneg hc i a) (fun e => (h i).ne ?_)
        rw [map_mul, <- e, zero_mul]
      have r (i : T) : 0 < value hc i b := by
        refine lt_of_le_of_ne (value_nonneg hc i b) (fun e => (h i).ne ?_)
        rw [map_mul, <- e, mul_zero]
      have p := ha l
      have q := hb r
      refine And.intro (mul_pos p.1 q.1) ?_
      have split (i : T) : Real.log (value hc i (a*b)) =
          Real.log (value hc i a) + Real.log (value hc i b) := by
        rw [map_mul, Real.log_mul (l i).ne' (r i).ne']
      rw [Real.log_mul p.1.ne' q.1.ne', mul_add]
      simp only [charge, split, mul_add, Finset.sum_add_distrib]
      exact add_le_add p.2 q.2

private theorem positive_index (hw : forall t, 0 <= w t) (hm : 0 < Finset.univ.sum w) :
    Exists fun i => 0 < w i := by
  by_contra bad
  apply hm.ne'
  exact Finset.sum_eq_zero fun i _ =>
    le_antisymm (le_of_not_gt (fun hi => bad (Exists.intro i hi))) (hw i)

private theorem Paid.bound (hw : forall t, 0 <= w t) (hm : 0 < Finset.univ.sum w)
    {a : Classes.{u, v, z} S F} {x : Real} (h : Paid hc w a x) :
    Exists fun d : Nat => And (PartitionBound a d) ((d : Real) <= x) := by
  classical
  induction h with
  | add _ _ l r =>
    refine Exists.intro _ (And.intro (l.choose_spec.1.add r.choose_spec.1) ?_)
    rw [Nat.cast_add]
    exact add_le_add l.choose_spec.2 r.choose_spec.2
  | @atom a x hx ha =>
    have small : Exists fun i => value hc i a <= x := by
      by_contra bad
      have lt (i : T) : x < value hc i a :=
        lt_of_not_ge (fun e => bad (Exists.intro i e))
      have p := ha (fun i => hx.trans_lt (lt i))
      have ltlog (i : T) := Real.log_lt_log p.1 (lt i)
      have j := positive_index hw hm
      apply p.2.not_gt
      rw [Finset.sum_mul]
      exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (ltlog i).le (hw i))
        (Exists.intro j.choose (And.intro (Finset.mem_univ _)
          (mul_lt_mul_of_pos_left (ltlog _) j.choose_spec)))
    let i := small.choose
    refine Exists.intro _ (And.intro (partitionBound_cut (c i) (hc i).1 (hc i).2 a) ?_)
    rw [<- value_eq hc]
    exact small.choose_spec

private def cap (hc : Proper c) (w : T -> Real) (a : Classes.{u, v, z} S F) : Real :=
  Real.exp (charge hc w a / Finset.univ.sum w)

private theorem paid_polynomial (hw : forall t, 0 <= w t) (hm : 0 < Finset.univ.sum w)
    {a : Classes.{u, v, z} S F} {x : Real}
    (e : SemiringComparison.Priced id (cap hc w) a x) : Paid hc w a x := by
  induction e with
  | nat k =>
    refine .atom (Nat.cast_nonneg _) (fun h => And.intro ?_ ?_)
    next =>
      have u := h (positive_index hw hm).choose
      rwa [map_natCast] at u
    next =>
      simp only [charge, map_natCast, Finset.sum_mul, le_refl]
  | input i =>
    refine .atom (Real.exp_pos _).le (fun _ => And.intro (Real.exp_pos _) ?_)
    change charge hc w i <= _
    rw [cap, Real.log_exp, mul_comm]
    exact le_of_eq (div_mul_cancel_of_imp (fun h => (hm.ne' h).elim)).symm
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

private theorem exists_below [Nontrivial S] (hc : Proper c) (hw : forall t, 0 <= w t)
    (hm : 0 < Finset.univ.sum w) :
    Exists fun f : RingHom (Classes.{u, v, z} S F) NNReal =>
      And (Monotone f) (forall a, (f a : Real) <= cap hc w a) := by
  let R : Set (Prod (Classes.{u, v, z} S F) (Classes.{u, v, z} S F)) := fun z => z.1 <= z.2
  have e := (SemiringComparison.exists_prices_iff_polynomials (r := R)
    (X := id) (p := cap hc w) (fun _ => le_rfl) (fun a b => le_trans a b) zero_le_class
    (fun a _ => addMono a le_rfl) (fun a _ => mulMono a le_rfl) exists_nat_ge
    (fun _ => (Real.exp_pos _).le)).mpr (by
      intro a x h d le
      have b := ((paid_polynomial hw hm h).bound hw hm).choose_spec
      exact (Nat.cast_le.mpr (b.1.diagonal_le le)).trans b.2)
  let f : RingHom (Classes.{u, v, z} S F) NNReal :=
    { toFun := fun a => NNReal.mk (e.choose a) (e.choose_spec.1 a)
      map_zero' := NNReal.eq (map_zero e.choose)
      map_one' := NNReal.eq (map_one e.choose)
      map_add' := fun a b => NNReal.eq (map_add e.choose a b)
      map_mul' := fun a b => NNReal.eq (map_mul e.choose a b) }
  exact Exists.intro f (And.intro (fun _ _ h => NNReal.coe_le_coe.mp (e.choose_spec.2.1 _ _ h))
    e.choose_spec.2.2)

/-- One monotone semiring homomorphism simultaneously obeys every
weighted cut upper bound for this fixed family. The inputs are all
tensor classes, over any field. The convention log zero equals zero
also gives the inequality at the zero class. -/
theorem exists_dominated [Nontrivial S] (hc : Proper c) (hw : forall t, 0 <= w t)
    (hm : 0 < Finset.univ.sum w) :
    Exists fun f : RingHom (Classes.{u, v, z} S F) NNReal =>
      And (Monotone f) (forall a, Finset.univ.sum w * Real.log (f a : Real) <=
        Finset.univ.sum fun t => w t * Real.log (cutRank (c t) a)) := by
  have r := exists_below.{u, v, z} (F := F) hc hw hm
  refine Exists.intro r.choose (And.intro r.choose_spec.1 ?_)
  intro a
  have eq : (Finset.univ.sum fun t => w t * Real.log (cutRank (c t) a)) =
      charge hc w a := by
    simp only [charge, value_eq]
  rw [eq]
  by_cases zero : a = 0
  case pos => simp [zero, charge]
  case neg =>
    have pos : 0 < (r.choose a : Real) :=
      NNReal.coe_pos.mpr (zero_lt_one.trans_le (spectral_bounds _ r.choose_spec.1 zero).1)
    have b := Real.log_le_log pos (r.choose_spec.2 a)
    rw [cap, Real.log_exp] at b
    have e := div_mul_cancel_of_imp (a := charge hc w a) (b := Finset.univ.sum w)
      (fun h => (hm.ne' h).elim)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right b hm.le).trans e.le

/-- The finite weighted price of every real tensor dominates the
scaled price from one ordinary spectral point, with no fit assumption. -/
theorem exists_price_upper [Nontrivial S] (hc : Proper c) (hw : forall t, 0 <= w t)
    (hm : 0 < Finset.univ.sum w) :
    Exists fun f : RingHom (Classes.{u, v, 0} S Real) NNReal =>
      And (Monotone f) (forall {X : S -> Type v} [forall s, Fintype (X s)] (A : Tensor Real X),
        Finset.univ.sum w * Real.log (f (ofTensor A) : Real) <= price c w A) := by
  have e := exists_dominated.{u, v, 0} (F := Real) hc hw hm
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro X fin A
  exact e.choose_spec.2 (ofTensor A)

/-- One fixed point below the entire weighted cut price. -/
def Below (c : T -> S -> Prop) (w : T -> Real)
    (f : RingHom (Classes.{u, v, z} S F) NNReal) : Prop :=
  And (Monotone f) (forall a, Finset.univ.sum w * Real.log (f a : Real) <=
    Finset.univ.sum fun t => w t * Real.log (cutRank (c t) a))

variable {f : RingHom (Classes.{u, v, z} S F) NNReal}

/-- Upper price of any binary shared label at the same point. -/
theorem Below.label_le (h : Below c w f) (hc : Proper c) (p : S -> Prop) (hp : Exists p) :
    labelPrice f (Finset.univ.sum w) p <= mass c w p := by
  classical
  let A := ofTensor (shared F p binaryZero.{v})
  have cost (i : T) : Real.log (cutRank (c i) A) =
      if Separates (c i) p then Real.log 2 else 0 := by
    rw [<- value_eq hc]
    have val : value hc i A = (cutPoint (c i) (hc i).1 (hc i).2 A : Real) := rfl
    rw [val, show A = ofTensor (shared F p binaryZero.{v}) from rfl,
      cutPoint_shared _ _ _ _ _ hp]
    have split : SplitsReaders (c i) p <-> Separates (c i) p := by
      simp only [SplitsReaders, Separates, and_comm]
    by_cases hs : Separates (c i) p <;> simp [split, hs]
  have pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  change Finset.univ.sum w / Real.log 2 * Real.log (f A : Real) <= _
  rw [div_mul_eq_mul_div]
  apply le_of_mul_le_mul_right _ pos
  rw [div_mul_cancel_of_imp (fun e => (pos.ne' e).elim)]
  apply (h.2 A).trans
  rw [mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cost]
  by_cases hs : Separates (c i) p <;> simp [hs]

variable [Nonempty S]

/-- In a network recovering the full label, the total slack above the
ambient mass bounds every individual deficit. Equality of total masses
therefore forces equality on every member at this same point. -/
theorem Below.network_deficit {I : Type*} (h : Below c w f) (hc : Proper c)
    (hm : 0 <= Finset.univ.sum w) (R : I -> S -> Prop) (s : Finset I)
    (ne : forall i, Membership.mem s i -> Exists (R i))
    (conn : ConnectsReaders (fun _ => True) R s) {i : I} (hi : Membership.mem s i) :
    mass c w (R i) - labelPrice f (Finset.univ.sum w) (R i) <=
      (s.sum fun j => mass c w (R j)) - Finset.univ.sum w := by
  classical
  have low := labelPrice_network f h.1 hm (fun _ => True) R s
    (Exists.intro (Classical.arbitrary S) trivial) ne conn
  rw [labelPrice_all] at low
  have upper (j : I) (hj : Membership.mem s j) :=
    sub_nonneg.mpr (h.label_le hc (R j) (ne j hj))
  refine le_trans (Finset.single_le_sum upper hi) ?_
  rw [Finset.sum_sub_distrib]
  exact sub_le_sub_left low _

/-- Exact agreement on every member of every tight recovering network. -/
theorem Below.network_eq {I : Type*} (h : Below c w f) (hc : Proper c)
    (hm : 0 <= Finset.univ.sum w) (R : I -> S -> Prop) (s : Finset I)
    (ne : forall i, Membership.mem s i -> Exists (R i))
    (conn : ConnectsReaders (fun _ => True) R s)
    (tight : (s.sum fun j => mass c w (R j)) <= Finset.univ.sum w)
    {i : I} (hi : Membership.mem s i) :
    labelPrice f (Finset.univ.sum w) (R i) = mass c w (R i) := by
  refine le_antisymm (h.label_le hc _ (ne i hi)) (sub_nonpos.mp ?_)
  exact (h.network_deficit hc hm R s ne conn hi).trans (sub_nonpos.mpr tight)

end WeightedCut

end TensorGeometry

end
