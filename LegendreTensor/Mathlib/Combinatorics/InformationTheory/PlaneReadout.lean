/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.SharedSum
import Mathlib.NumberTheory.Bertrand

/-!
# Distributed equality and controlled addition on a finite plane

Store one negative per point and one total per selected line.
For a fixed center all the reads are disjoint. Assign one different
test to each slope. The row decompositions differ, but an incorrect
total is rejected on some row regardless of those decompositions.
-/

set_option autoImplicit false

namespace FiniteChannel.Dyadic
noncomputable section

variable {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Line totals use the slope index and intercept. The other cells
contain the negatives of the original message. -/
def memory (a : Fin (8 * t) -> K) (x : Prod K K -> ZMod (2 ^ t)) :
    Sum (Prod (Fin (8 * t)) K) (Prod K K) -> ZMod (2 ^ t) :=
  Sum.elim (fun p => Finset.univ.sum (fun u => x (u, a p.1*u+p.2))) (fun w => -x w)

/-- Use the central slot for the whole line and the others for corrections. -/
def address (a : Fin (8 * t) -> K) (v : Prod K K) (i : Fin (8 * t)) (u : K) :
    Sum (Prod (Fin (8 * t)) K) (Prod K K) :=
  if u = 0 then Sum.inl (i, v.2 - a i*v.1) else Sum.inr (v.1+u, v.2+a i*u)

omit [Fintype K] in
theorem disjoint_reads (a : Fin (8 * t) -> K) (ha : Function.Injective a) (v : Prod K K) :
    Function.Injective (fun p : Prod (Fin (8 * t)) K => address a v p.1 p.2) := by
  intro p q h
  cases p
  cases q
  rename_i i u j w
  change address a v i u = address a v j w at h
  by_cases hu : u = 0
  next =>
    subst u
    by_cases hw : w = 0
    next =>
      subst w
      simp [address] at h
      rw [h.1]
    next => simp [address, hw] at h
  next =>
    by_cases hw : w = 0
    next => simp [address, hu, hw] at h
    next =>
      have e := Sum.inr.inj (by simpa only [address, hu, hw, ite_false] using h :
        (Sum.inr (v.1+u, v.2+a i*u) : Sum (Prod (Fin (8 * t)) K) (Prod K K)) =
          Sum.inr (v.1+w, v.2+a j*w))
      have eq : u = w := add_left_cancel (congrArg Prod.fst e)
      subst w
      have mul : a i*u = a j*u := add_left_cancel (congrArg Prod.snd e)
      have z : (a i-a j)*u = 0 := by rw [sub_mul, mul, sub_self]
      rw [ha (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hu))]

/-- Actual cells read on one row. -/
def row (a : Fin (8 * t) -> K) (x : Prod K K -> ZMod (2 ^ t)) (v : Prod K K)
    (i : Fin (8 * t)) : List (ZMod (2 ^ t)) :=
  Finset.univ.toList.map fun u => memory a x (address a v i u)

theorem row_total (a : Fin (8 * t) -> K) (x : Prod K K -> ZMod (2 ^ t)) (v : Prod K K)
    (i : Fin (8 * t)) : (row a x v i).sum = x v := by
  let f := fun u : K => x (v.1+u, v.2+a i*u)
  let m := fun u : K => memory a x (address a v i u)
  have shift : Finset.univ.sum f =
      Finset.univ.sum (fun u => x (u, a i*u+(v.2-a i*v.1))) := by
    refine Fintype.sum_equiv (Equiv.addLeft v.1) _ _ ?_
    intro u
    change x (v.1+u, v.2+a i*u) = x (v.1+u, a i*(v.1+u)+(v.2-a i*v.1))
    rw [show a i*(v.1+u)+(v.2-a i*v.1) = v.2+a i*u by ring]
  have each (u : K) : m u + f u = if u = 0 then Finset.univ.sum f + x v else 0 := by
    by_cases e : u = 0
    next =>
      subst u
      rw [shift]
      simp [m, memory, address, f]
    next => simp [m, memory, address, f, e]
  change (Finset.univ.toList.map m).sum = x v
  rw [<- List.sum_toFinset m (Finset.nodup_toList _), Finset.toList_toFinset]
  have eq : Finset.univ.sum m + Finset.univ.sum f = x v + Finset.univ.sum f := by
    rw [<- Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u _ => each u)]
    simp [add_comm]
  exact add_right_cancel eq

/-- A product of short sums. The factor indexed by i uses only its own row. -/
def score (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (R : Prod (Fin (8 * t)) (Fin (8 * Fintype.card K + 1)) -> ZMod (2 ^ t) -> Complex)
    (x : Prod K K -> ZMod (2 ^ t)) (v : Prod K K) (g : ZMod (2 ^ t)) : Complex :=
  Finset.univ.prod fun i : Fin (8 * t) =>
    Finset.univ.sum fun j : Fin (8 * Fintype.card K + 1) =>
      ((row a x v i).map (response A (Fintype.card K) (i,j))).prod * R (i,j) g

theorem exact_score (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (ok : stableRows A) :
    Exists fun R : Prod (Fin (8 * t)) (Fin (8 * Fintype.card K + 1)) -> ZMod (2 ^ t) -> Complex =>
      forall (x : Prod K K -> ZMod (2 ^ t)) (v : Prod K K) (g : ZMod (2 ^ t)),
        score a A R x v g = if x v = g then 1 else 0 := by
  refine Exists.elim (row_response A (Fintype.card K)) fun R h => Exists.intro R ?_
  intro x v g
  let s := Fintype.card K
  let c := fun i => accept s (A i) ((row a x v i).map (symbol s (A i))).sum g
  have test := ok s (row a x v) (x v) (by intro i; simp [row, s]) (row_total a x v)
  unfold score
  simp only [h]
  by_cases e : x v = g
  next =>
    subst g
    unfold s at test
    simp [test.1]
  next =>
    rw [ite_eq_right e]
    change Finset.univ.prod (fun i => (c i : Complex)) = 0
    by_contra ne
    have low : Finset.univ.sum (fun _ : Fin (8 * t) => 1) <= Finset.univ.sum c := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.one_le_iff_ne_zero.mpr (fun z => (Finset.prod_ne_zero_iff.mp ne i hi)
        (Nat.cast_eq_zero.mpr z))
    have high : Finset.univ.sum c < 6*t := test.2 g e
    simp at low
    omega

/-- The full list of frequencies when the row product is expanded. -/
theorem score_expansion (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (R : Prod (Fin (8 * t)) (Fin (8 * Fintype.card K + 1)) -> ZMod (2 ^ t) -> Complex)
    (x : Prod K K -> ZMod (2 ^ t)) (v : Prod K K) (g : ZMod (2 ^ t)) :
    score a A R x v g =
      Finset.univ.sum (fun b : Fin (8 * t) -> Fin (8 * Fintype.card K + 1) =>
        Finset.univ.prod fun i =>
          ((row a x v i).map (response A (Fintype.card K) (i,b i))).prod * R (i,b i) g) := by
  unfold score
  rw [Fintype.prod_sum]

/-- Add a guessed label at v, weighted by its score. -/
def shiftAt (d : Prod K K -> ZMod (2 ^ t) -> Complex) (v : Prod K K)
    (f : (Prod K K -> ZMod (2 ^ t)) -> Complex) (b : Prod K K -> ZMod (2 ^ t)) : Complex :=
  Finset.univ.sum fun g => d v g * f (b + Pi.single v g)

omit [Field K] [Fintype K] in
private theorem shift_list (x : Prod K K -> ZMod (2 ^ t))
    (d : Prod K K -> ZMod (2 ^ t) -> Complex)
    (h : forall v g, d v g = if x v = g then 1 else 0)
    (vs : List (Prod K K)) (f : (Prod K K -> ZMod (2 ^ t)) -> Complex)
    (b : Prod K K -> ZMod (2 ^ t)) :
    vs.foldr (shiftAt d) f b = f (b + (vs.map fun v => Pi.single v (x v)).sum) := by
  induction vs generalizing b with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldr_cons, shiftAt, h, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, List.map_cons, List.sum_cons]
    rw [ih, add_assoc]

omit [Field K] in
theorem controlled_add (x : Prod K K -> ZMod (2 ^ t))
    (d : Prod K K -> ZMod (2 ^ t) -> Complex)
    (h : forall v g, d v g = if x v = g then 1 else 0)
    (f : (Prod K K -> ZMod (2 ^ t)) -> Complex) (b : Prod K K -> ZMod (2 ^ t)) :
    Finset.univ.toList.foldr (shiftAt d) f b = f (b + x) := by
  rw [shift_list x d h, <- List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, Finset.univ_sum_single]

/-- Choose enough slopes and bound both the storage and the number of
local terms. The expansion count is before collecting or deleting terms. -/
theorem plane_size (t : Nat) (ht : 0 < t) :
    Exists fun q : Nat => Exists fun prime : Nat.Prime q =>
      letI : Fact (Nat.Prime q) := Fact.mk prime
      8 * t < q /\ q <= 16*t /\
      Exists fun a : Fin (8 * t) -> ZMod q =>
        Function.Injective a /\
        Fintype.card (Sum (Prod (Fin (8 * t)) (ZMod q)) (Prod (ZMod q) (ZMod q))) <= 384*t^2 /\
        Fintype.card (Prod (Fin (8 * t)) (Fin (8*Fintype.card (ZMod q)+1))) <= 1032*t^2 /\
        Fintype.card (Fin (8 * t) -> Fin (8*Fintype.card (ZMod q)+1)) = (8*q+1)^(8 * t) := by
  refine Exists.elim (Nat.exists_prime_lt_and_le_two_mul (8 * t) (by omega)) fun q h => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk h.1
  have hi : q <= 16*t := by omega
  refine Exists.intro q (Exists.intro h.1 (And.intro h.2.1 (And.intro hi ?_)))
  refine Exists.intro (fun i => (i.val : ZMod q)) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  next =>
    intro i j eq
    apply Fin.ext
    have e := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (i.isLt.trans h.2.1),
      ZMod.val_natCast_of_lt (j.isLt.trans h.2.1)] at e
    exact e
  next =>
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    nlinarith only [Nat.mul_le_mul_left t hi, Nat.mul_le_mul hi hi]
  next =>
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    nlinarith only [Nat.mul_le_mul_left t hi, Nat.mul_le_mul_left t (show 1 <= t from ht)]
  next => rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]

/-- The sum of the row widths beats the number of labels.
This does not bound the width of the fully expanded product. -/
theorem local_saving (t : Nat) (ht : 19 <= t) : 1032 * t^2 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ 2]
    nlinarith only [ih, ht, Nat.mul_le_mul_right t ht]

end
end FiniteChannel.Dyadic
