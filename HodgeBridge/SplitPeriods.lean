/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.SumChannels
import PeriodAgreement

/-!
# Independent local access to the period comparison

The low width of the agreement matrix uses complete labels.
Here the first label is given as a sum. Even when the other label is
free, an arbitrary bounded decoder of independent messages pays for
the number of summands. Shared choices of a test are outside this model.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The finite index of a dyadic group element. -/
def periodIndex (t : Nat) (a : ZMod (2^t)) : Fin (2^t) := Fin.mk a.val a.val_lt

/-- Cost of evaluating a score to uniform additive error e. The proposed
sum is free. Each addend uses one symbol with independent randomness. -/
def splitCost (t : Nat) (S : Matrix (Fin (2^t)) (Fin (2^t)) Rat) : Prop :=
  forall (Y : Type) [Fintype Y] (C : Nat -> ZMod (2^t) -> FiniteChannel.Law Y)
    (F : List Y -> ZMod (2^t) -> Real) (s : Nat) (e : Real),
    (forall ys g, 0 <= F ys g /\ F ys g <= 1) ->
    (forall xs : List (ZMod (2^t)), xs.length = s -> forall g,
      abs (FiniteChannel.read C xs F g -
        (S (periodIndex t xs.sum) (periodIndex t g) : Real)) <= e) ->
    0 <= e -> e <= 1/8 -> t^2 <= s ->
    ((e = 0 -> 65 <= t -> 2^t < 2 * Fintype.card Y) /\
      (257 <= t -> 2^t < 2 * Fintype.card Y))

set_option maxHeartbeats 1200000 in
theorem splitCost_of_test (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (test : exactPeriodTest X p B v x t)
    (S : Matrix (Fin (2^t)) (Fin (2^t)) Rat)
    (score : forall i j, (cycleMatch X p B v t i j -> S i j = 1) /\
      (Not (cycleMatch X p B v t i j) -> 0 <= S i j /\ S i j < 1/2)) :
    splitCost t S := by
  intro Y _ C F s e hf approx he small len
  have gap (xs : List (ZMod (2^t))) (hs : xs.length = s) (b : ZMod (2^t))
      (hb : Not (b = 0)) :
      1/2 - 2*e <= FiniteChannel.read C xs F xs.sum -
        FiniteChannel.read C xs F (xs.sum+b) := by
    let i := periodIndex t xs.sum
    let j := periodIndex t (xs.sum+b)
    have same : S i i = 1 := (score i i).1 ((test.1 i i).1.mpr rfl)
    have no : Not (cycleMatch X p B v t i j) := by
      intro yes
      have h : xs.sum = xs.sum + b :=
        ZMod.val_injective _ (Fin.ext_iff.mp ((test.1 i j).1.mp yes))
      exact hb (add_left_cancel (h.symm.trans (add_zero xs.sum).symm))
    have low : (S i j : Real) < ((1/2 : Rat) : Real) :=
      Rat.cast_lt.mpr ((score i j).2 no).2
    have u := (abs_le.mp (approx xs hs xs.sum)).1
    have w := (abs_le.mp (approx xs hs (xs.sum+b))).2
    change -e <= _ - (S i i : Real) at u
    change _ - (S i j : Real) <= e at w
    rw [same, Rat.cast_one] at u
    norm_num at low
    linarith only [u, w, low]
  have bound (cheap : 2 * Fintype.card Y <= 2^t) :
      (s : Real) * (1/8 - e/2)^2 <= (t : Real) := by
    have h : 2 * (Fintype.card Y : Real) <= 2^t := by exact_mod_cast cheap
    have pos : (0 : Real) < 2^t := by positivity
    have a : (Fintype.card Y : Real) / 2^t <= 1/2 := by
      field_simp
      linarith
    have k := FiniteChannel.sum_bound C F hf s (1/2 - 2*e) (1/8 - e/2)
      (by linarith) (by linarith) (by
        rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith only [mul_nonneg (show 0 <= 1/2 - 2*e by linarith)
          (sub_nonneg.mpr a)]) gap
    rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at k
    exact k.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 2)]))
  have l : (t : Real)^2 <= s := by exact_mod_cast len
  constructor
  next =>
    intro zero large
    by_contra! cheap
    have k := bound cheap
    rw [zero] at k
    have h : (65 : Real) <= t := by exact_mod_cast large
    nlinarith only [h, l, k]
  next =>
    intro large
    by_contra! cheap
    have k := bound cheap
    have h : (257 : Real) <= t := by exact_mod_cast large
    have a : (1/16 : Real)^2 <= (1/8 - e/2)^2 := by nlinarith
    nlinarith only [h, l, k, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg s)]

/-- The very same matrix admits the short factorization and requires
large independent message alphabets at quadratic length. -/
def splitPeriodAgreement (v : hodgeClasses Rat X p) (t : Nat) : Prop :=
  Exists fun S : Matrix (Fin (2^t)) (Fin (2^t)) Rat =>
  Exists fun U : Matrix (Fin (2^t)) (Prod (Fin t) (Fin 16)) Complex =>
  Exists fun V : Matrix (Prod (Fin t) (Fin 16)) (Fin (2^t)) Complex =>
    (forall i j, (U * V) i j = (S i j : Complex) /\
      (cycleMatch X p B v t i j -> S i j = 1) /\
      (Not (cycleMatch X p B v t i j) -> 0 <= S i j /\ S i j < 1/2)) /\
    splitCost t S

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- For one fixed Hodge input and observer, retain the exact cost
comparison and the independent message cost at every positive depth. -/
theorem not_hodge_split_periods (failure : Not HodgeConjecture) :
    Exists fun Y : CycleBase =>
    Exists fun integral : IsIntegral Y.left =>
    Exists fun smooth : Smooth Y.hom =>
    Exists fun projective : IsProjective Y.hom =>
    Exists fun q : Nat =>
      letI := integral
      letI := smooth
      letI := projective
      0 < q /\ Exists fun v : hodgeClasses Rat Y q =>
        fullRankReadings Y q v /\
        Exists fun n : Nat =>
        Exists fun A : Module.Basis (Sum Unit (Fin n)) Rat (PeriodDomain Y q) =>
        Exists fun x : PeriodDomain Y q =>
          integralPeriods Y q A v.val /\ Membership.mem (periodLattice Y q A) x /\
          liftsEverywhere Y q x /\ forall t : Nat, 0 < t ->
            exactPeriodTest Y q A v x t /\ splitPeriodAgreement Y q A v t := by
  refine Exists.elim (not_hodge_period_agreement failure) (fun Y hy => ?_)
  refine Exists.elim hy (fun integral hi => Exists.elim hi (fun smooth hs => ?_))
  refine Exists.elim hs (fun projective hp => Exists.elim hp (fun q hq => ?_))
  refine Exists.intro Y (Exists.intro integral (Exists.intro smooth
    (Exists.intro projective (Exists.intro q ?_))))
  refine And.intro hq.1 ?_
  refine Exists.elim hq.2 (fun v hv => Exists.intro v (And.intro hv.1 ?_))
  refine Exists.elim hv.2 (fun n hn => Exists.elim hn (fun A ha => Exists.elim ha (fun x h => ?_)))
  refine Exists.intro n (Exists.intro A (Exists.intro x
    (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 ?_)))))
  intro t pos
  have test := (h.2.2.2 t pos).1
  refine And.intro test ?_
  refine Exists.elim (h.2.2.2 t pos).2 (fun W hw => Exists.elim hw (fun S hs => ?_))
  refine Exists.elim hs (fun U hu => Exists.elim hu (fun V hv => ?_))
  have score := hv.2.2.1
  exact Exists.intro S (Exists.intro U (Exists.intro V
    (And.intro (fun i j => And.intro (score i j).1 (score i j).2.2)
      (splitCost_of_test Y q A v x t test S (fun i j => (score i j).2.2)))))

end
end LegendreTensor.Hodge
