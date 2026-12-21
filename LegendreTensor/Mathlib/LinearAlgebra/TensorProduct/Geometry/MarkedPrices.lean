/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderSlice

/-!
# Full price on a prescribed shared label

A single point below the weighted log rank on every class prices a
particular shared bit at full scale exactly when the positive cuts
all split its readers. The choice of point may depend on the reader
set. The proof keeps this bit on the exact side of the mixed test.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

open Classes SemiringComparison

universe u v z

private theorem polynomial_induction {A : Type*} [CommSemiring A] {p : A -> Real}
    {a : A} {x : Real} (h : Priced id p a x) (L : A -> Real -> Prop)
    (word : forall a x, ExactWord id p (fun _ => True) a x -> L a x)
    (add : forall a b x y, L a x -> L b y -> L (a+b) (x+y)) : L a x := by
  induction h generalizing L with
  | nat n => exact word _ _ (.nat n)
  | input i => exact word _ _ (.input i trivial)
  | add _ _ l r => exact add _ _ _ _ (l L word add) (r L word add)
  | @mul a b x y _ _ l r =>
    apply l (fun c t => L (c*b) (t*y))
    next =>
      intro c t w
      apply r (fun e s => L (c*e) (t*s))
      next => exact fun _ _ v => word _ _ (w.mul v)
      next =>
        intro i j s u h k
        rw [mul_add, mul_add]
        exact add _ _ _ _ h k
    next =>
      intro i j s u h k
      rw [add_mul, add_mul]
      exact add _ _ _ _ h k

variable {S : Type u} [Fintype S] {F : Type z} [Field F]
    {T : Type*} [Fintype T] {c : T -> S -> Prop} {w : T -> Real} {p : S -> Prop}

private def mark (F : Type z) [Field F] (p : S -> Prop) : Classes.{u, v, z} S F :=
  ofTensor (shared F p binaryZero.{v})

private theorem exact_lower {q : Classes.{u, v, z} S F -> Real}
    (hq : q (mark F p) = 2) {a : Classes.{u, v, z} S F} {x : Real}
    (h : ExactWord id q (fun t => t = mark F p) a x) :
    Or (x = 0) (Exists fun J : Type v => Exists fun _ : Fintype J => Exists fun j : J =>
      And ((Fintype.card J : Real) = x) (ofTensor (shared F p j) <= a)) := by
  classical
  induction h with
  | nat n =>
    by_cases zero : n = 0
    next => exact Or.inl (by simp [zero])
    next =>
      let J := ULift.{v} (Fin n)
      let j : J := ULift.up (Fin.mk 0 (Nat.pos_of_ne_zero zero))
      refine Or.inr (Exists.intro J (Exists.intro inferInstance
        (Exists.intro j (And.intro (by simp [J]) ?_))))
      have lim := shared_le_card (F := F) p j
      simpa [J] using lim
  | input i hi =>
    subst i
    exact Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro binaryZero.{v}
      (And.intro (by simp [hq]) le_rfl))))
  | mul _ _ l r =>
    rcases l with zero | h
    next => exact Or.inl (by rw [zero, zero_mul])
    rcases r with zero | k
    next => exact Or.inl (by rw [zero, mul_zero])
    let J := h.choose
    let K := k.choose
    let : Fintype J := h.choose_spec.choose
    let : Fintype K := k.choose_spec.choose
    let j : J := h.choose_spec.choose_spec.choose
    let i : K := k.choose_spec.choose_spec.choose
    have u := h.choose_spec.choose_spec.choose_spec
    have v := k.choose_spec.choose_spec.choose_spec
    refine Or.inr (Exists.intro (Prod J K) (Exists.intro inferInstance
      (Exists.intro (j,i) (And.intro ?_ ?_))))
    next =>
      rw [Fintype.card_prod, Nat.cast_mul]
      exact congr (congrArg (fun x : Real => (fun y : Real => x*y)) u.1) v.1
    next =>
      rw [<- tensor_shared]
      exact mulMono u.2 v.2

private def vcut (hc : Proper c) (i : T) : RingHom (Classes.{u, v, z} S F) Real :=
  NNReal.toRealHom.comp (cutPoint (c i) (hc i).1 (hc i).2)

omit [Fintype T] in
private theorem vcut_eq (hc : Proper c) (i : T) (a : Classes.{u, v, z} S F) :
    vcut hc i a = (cutRank (c i) a : Real) := NNReal.coe_natCast _

private def logSum (hc : Proper c) (w : T -> Real) (a : Classes.{u, v, z} S F) : Real :=
  Finset.univ.sum fun t => w t * Real.log (vcut hc t a)

private def quoteRank (hc : Proper c) (w : T -> Real) (a : Classes.{u, v, z} S F) : Real :=
  Real.exp (logSum hc w a / Finset.univ.sum w)

private theorem has_weight (hw : forall i, 0 <= w i) (hm : 0 < Finset.univ.sum w) :
    Exists fun i => 0 < w i := by
  by_contra bad
  apply hm.ne'
  exact Finset.sum_eq_zero fun i _ =>
    le_antisymm (le_of_not_gt (fun hi => bad (Exists.intro i hi))) (hw i)

variable {hc : Proper c}

private theorem log_word (hw : forall t, 0 <= w t) (hm : 0 < Finset.univ.sum w)
    {a : Classes.{u, v, z} S F} {x : Real}
    (h : ExactWord id (quoteRank hc w) (fun _ => True) a x)
    (pos : forall i, 0 < w i -> 0 < vcut hc i a) :
    And (0 < x) (logSum hc w a = Finset.univ.sum w * Real.log x) := by
  induction h with
  | nat k =>
    have t := has_weight hw hm
    have p := pos _ t.choose_spec
    rw [map_natCast] at p
    exact And.intro p (by simp only [logSum, map_natCast, Finset.sum_mul])
  | input i _ =>
    refine And.intro (Real.exp_pos _) ?_
    rw [quoteRank, Real.log_exp, mul_comm]
    exact (div_mul_cancel_of_imp (fun h => (hm.ne' h).elim)).symm
  | @mul a b x y _ _ l r =>
    have left (i : T) (hi : 0 < w i) : 0 < vcut hc i a := by
      have u := pos i hi
      rw [map_mul, vcut_eq, vcut_eq] at u
      rw [vcut_eq]
      exact pos_of_mul_pos_left u (Nat.cast_nonneg _)
    have right (i : T) (hi : 0 < w i) : 0 < vcut hc i b := by
      have u := pos i hi
      rw [map_mul, vcut_eq, vcut_eq] at u
      rw [vcut_eq]
      exact pos_of_mul_pos_right u (Nat.cast_nonneg _)
    have u := l left
    have v := r right
    refine And.intro (mul_pos u.1 v.1) ?_
    rw [Real.log_mul u.1.ne' v.1.ne', mul_add, <- u.2, <- v.2]
    unfold logSum
    rw [<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (hw i) with e | e
    next => simp [<- e]
    next => rw [map_mul, Real.log_mul (left i e).ne' (right i e).ne', mul_add]

private theorem word_cost (hw : forall t, 0 <= w t) (hm : 0 < Finset.univ.sum w)
    (hit : forall t, 0 < w t -> SplitsReaders (c t) p)
    (a : Classes.{u, v, z} S F) (x : Real)
    (h : ExactWord id (quoteRank hc w) (fun _ => True) a x) :
    Exists fun d : Nat => And (ReaderBound p a d) ((d : Real) <= x) := by
  have nonneg := h.priced.nonneg (fun _ => (Real.exp_pos _).le)
  have small : Exists fun i => And (0 < w i) (vcut hc i a <= x) := by
    by_contra bad
    have lt (i : T) (hi : 0 < w i) : x < vcut hc i a :=
      lt_of_not_ge (fun e => bad (Exists.intro i (And.intro hi e)))
    have u := log_word hw hm h (fun i hi => nonneg.trans_lt (lt i hi))
    have loglt (i : T) (hi : 0 < w i) := Real.log_lt_log u.1 (lt i hi)
    have t := has_weight hw hm
    apply u.2.symm.not_lt
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum ?_ (Exists.intro t.choose (And.intro (Finset.mem_univ _)
      (mul_lt_mul_of_pos_left (loglt _ t.choose_spec) t.choose_spec)))
    intro i _
    rcases eq_or_lt_of_le (hw i) with e | e
    next => simp [<- e]
    next => exact mul_le_mul_of_nonneg_left (loglt i e).le e.le
  refine Exists.intro _ (And.intro (readerBound_cut _ (hit _ small.choose_spec.1) a) ?_)
  rw [<- vcut_eq hc]
  exact small.choose_spec.2

private theorem exact_quote (hc : Proper c) (hw : forall i, 0 <= w i)
    (hm : 0 < Finset.univ.sum w) (hit : forall t, 0 < w t -> SplitsReaders (c t) p) :
    quoteRank hc w (mark.{u, v, z} F p) = 2 := by
  have all : logSum hc w (mark.{u, v, z} F p) = Finset.univ.sum w * Real.log 2 := by
    rw [logSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (hw i) with e | e
    next => simp [<- e]
    next =>
      have s := cutPoint_shared_split (F := F) _ (hc i).1 (hc i).2 p binaryZero.{v} (hit i e)
      change w i * Real.log
        (cutPoint (c i) (hc i).1 (hc i).2 (ofTensor (shared F p binaryZero.{v})) : Real) = _
      rw [s, NNReal.coe_natCast, Fintype.card_ulift, Fintype.card_fin, Nat.cast_ofNat]
  have div : Finset.univ.sum w * Real.log 2 / Finset.univ.sum w = Real.log 2 :=
    (div_eq_iff hm.ne').mpr (mul_comm _ _)
  rw [quoteRank, all, div, Real.exp_log zero_lt_two]

private theorem marked_comparison [Nontrivial (Subtype p)] (hc : Proper c)
    (hw : forall i, 0 <= w i) (hm : 0 < Finset.univ.sum w)
    (hit : forall t, 0 < w t -> SplitsReaders (c t) p) :
    MixedComparison id (quoteRank hc w) (fun a => a = mark.{u, v, z} F p) := by
  intro a b x y l r le
  have q := exact_lower (exact_quote hc hw hm hit) l
  rcases q with zero | h
  next =>
    rw [zero]
    exact r.nonneg (fun _ => (Real.exp_pos _).le)
  next =>
    have cost := polynomial_induction r
      (fun t u => Exists fun n : Nat => And (ReaderBound p t n) ((n : Real) <= u))
      (word_cost hw hm hit) (by
        intro i j s t u v
        refine Exists.intro _ (And.intro (u.choose_spec.1.add v.choose_spec.1) ?_)
        rw [Nat.cast_add]
        exact add_le_add u.choose_spec.2 v.choose_spec.2)
    let J := h.choose
    let : Fintype J := h.choose_spec.choose
    let j : J := h.choose_spec.choose_spec.choose
    have f := h.choose_spec.choose_spec.choose_spec
    have bound := cost.choose_spec.1.shared_le j (f.2.trans le)
    exact f.1.ge.trans ((Nat.cast_le.mpr bound).trans cost.choose_spec.2)

omit [Fintype S] in
private theorem nontrivial_readers {d : S -> Prop} (hit : SplitsReaders d p) :
    Nontrivial (Subtype p) := by
  let i : Subtype p := Subtype.mk hit.1.choose hit.1.choose_spec.1
  let j : Subtype p := Subtype.mk hit.2.choose hit.2.choose_spec.1
  refine Nontrivial.mk (Exists.intro i (Exists.intro j ?_))
  intro eq
  have di : d i.val := hit.1.choose_spec.2
  have dj : Not (d j.val) := hit.2.choose_spec.2
  rw [eq] at di
  exact dj di

omit [Fintype S] in
/-- Equality of the separating mass with the total is equivalent to a
split on every cut of positive weight. Zero weight cuts are unrestricted. -/
theorem full_mass_iff (hw : forall i, 0 <= w i) (p : S -> Prop) :
    mass c w p = Finset.univ.sum w <->
      forall t, 0 < w t -> SplitsReaders (c t) p := by
  classical
  have split_iff (i : T) : SplitsReaders (c i) p <-> Separates (c i) p := by
    simp only [SplitsReaders, Separates, and_comm]
  constructor
  next =>
    intro h t ht
    by_contra bad
    apply lt_irrefl (mass c w p)
    exact lt_of_lt_of_eq (Finset.sum_lt_sum (s := Finset.univ)
      (f := fun i => if Separates (c i) p then w i else 0)
      (fun i _ => by split <;> first | exact le_rfl | exact hw i)
      (Exists.intro t (And.intro (Finset.mem_univ _)
        (by rw [ite_eq_right (fun e => bad ((split_iff t).mpr e))]; exact ht)))) h.symm
  next =>
    intro hit
    apply Finset.sum_congr rfl
    intro t _
    rcases eq_or_lt_of_le (hw t) with h | h
    next => simp [<- h]
    next => exact ite_eq_left ((split_iff t).mp (hit t h))

/-- Existence of a common point below all upper prices that also gives
a specified nonempty reader set the full price per bit. -/
theorem exists_full_iff (hc : Proper c) (hw : forall i, 0 <= w i)
    (hm : 0 < Finset.univ.sum w) (p : S -> Prop) (hp : Exists p) :
    (Exists fun f : RingHom (Classes.{u, v, z} S F) NNReal =>
      And (Below c w f) (labelPrice f (Finset.univ.sum w) p = Finset.univ.sum w)) <->
    forall t, 0 < w t -> SplitsReaders (c t) p := by
  classical
  constructor
  next =>
    intro e
    have low := e.choose_spec.1.label_le hc p hp
    rw [e.choose_spec.2] at low
    apply (full_mass_iff hw p).mp
    refine le_antisymm ?_ low
    exact Finset.sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact hw i
  next =>
    intro hit
    have t := has_weight hw hm
    let : Nontrivial (Subtype p) := nontrivial_readers (hit _ t.choose_spec)
    let : Nonempty S := Nonempty.intro hp.choose
    have opt := (exists_mixed_iff (F := F) id (quoteRank hc w)
      (fun a => a = mark.{u, v, z} F p) (fun _ => (Real.exp_pos _).le)).mpr
        (marked_comparison hc hw hm hit)
    let f := opt.choose
    have mono : Monotone f := opt.choose_spec.1
    refine Exists.intro f (And.intro (And.intro mono ?_) ?_)
    next =>
      intro a
      have eq : (Finset.univ.sum fun t => w t * Real.log (cutRank (c t) a)) =
          logSum hc w a := by simp only [logSum, vcut_eq]
      rw [eq]
      by_cases zero : a = 0
      next => simp [zero, logSum]
      next =>
        have pos : 0 < (f a : Real) :=
          NNReal.coe_pos.mpr (zero_lt_one.trans_le (spectral_bounds _ mono zero).1)
        have price : (f a : Real) <= quoteRank hc w a := opt.choose_spec.2.1 a
        have val := Real.log_le_log pos price
        rw [quoteRank, Real.log_exp] at val
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right val hm.le).trans
          (div_mul_cancel_of_imp (fun h => (hm.ne' h).elim)).le
    next =>
      have fixed : (f (mark F p) : Real) = 2 :=
        (opt.choose_spec.2.2 _ rfl).trans (exact_quote hc hw hm hit)
      change Finset.univ.sum w / Real.log 2 * Real.log (f (mark F p) : Real) = _
      rw [fixed]
      exact ((div_eq_iff (Real.log_pos one_lt_two).ne').mp rfl).symm

end WeightedCut

end TensorGeometry

end
