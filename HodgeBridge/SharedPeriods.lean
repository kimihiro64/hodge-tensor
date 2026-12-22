/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.SharedSum
import SplitPeriods

/-!
# Shared tests of distributed period labels

At quadratic length one shared index changes the cost of a constant
gap. The comparison gives the receiver the proposed label in full and
places no bound on computation. It does not construct cycle samples.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

open FiniteChannel

private theorem width (t : Nat) (ht : 19 <= t) :
    8*t * (8*t^2+1) < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ 2]
    nlinarith only [ih, ht, Nat.mul_le_mul_right t ht, Nat.mul_le_mul_right (t^2) ht]

private theorem alphabet (t : Nat) (ht : 257 <= t) :
    2 * (8*t^2+1) <= 2^t := by
  have start : 16 <= t := by omega
  clear ht
  induction t, start using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ 2]
    nlinarith

/-- A uniform gap on the period comparison costs more than half the
label space when all messages are independent. -/
theorem period_gap_cost (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 257 <= t) (test : exactPeriodTest X p B v x t)
    (Y : Type) [Fintype Y] (C : Nat -> ZMod (2^t) -> Law Y)
    (F : List Y -> ZMod (2^t) -> Real) (hf : forall ys g, 0 <= F ys g /\ F ys g <= 1)
    (gap : forall xs : List (ZMod (2^t)), xs.length = t^2 -> forall g,
      Not (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g)) ->
      1/4 <= FiniteChannel.read C xs F xs.sum - FiniteChannel.read C xs F g) :
    2^t < 2 * Fintype.card Y := by
  by_contra! cheap
  have h : 2 * (Fintype.card Y : Real) <= 2^t := by exact_mod_cast cheap
  have pos : (0 : Real) < 2^t := by positivity
  have a : (Fintype.card Y : Real) / 2^t <= 1/2 := by
    field_simp
    linarith
  have k := sum_bound C F hf (t^2) (1/4) (1/16) (by norm_num) (by norm_num)
    (by rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat]; linarith) (by
      intro xs len b hb
      apply gap xs len (xs.sum+b)
      intro yes
      have e : xs.sum = xs.sum + b :=
        ZMod.val_injective _ (Fin.ext_iff.mp ((test.1 _ _).1.mp yes))
      exact hb (add_left_cancel (e.symm.trans (add_zero xs.sum).symm)))
  rw [ZMod.card, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at k
  have u := k.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 2)]))
  have high : (257 : Real) <= t := by exact_mod_cast ht
  nlinarith only [u, high]

/-- The same comparison of cycle labels with one shared index and
with independent messages. The width bound counts all scalar products
after summing over that index. -/
def sharedPeriods (v : hodgeClasses Rat X p) (t : Nat) : Prop :=
  (Exists fun A : Fin (8*t) -> ZMod (2^t) =>
    forall s : Nat,
      (0 < s -> Function.Injective (fun x => fun i => Dyadic.symbol s (A i) x)) /\
      (Exists fun L : Prod (Fin (8*t)) (Fin (8*s+1)) -> ZMod (2^t) -> Complex =>
       Exists fun R : Prod (Fin (8*t)) (Fin (8*s+1)) -> ZMod (2^t) -> Complex =>
       forall (xs : List (ZMod (2^t))) (g : ZMod (2^t)),
         Finset.univ.sum (fun i => (xs.map (L i)).prod * R i g) =
           (Dyadic.votes A s xs g : Complex)) /\
      forall xs : List (ZMod (2^t)), xs.length = s -> forall g : ZMod (2^t),
        (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g) ->
          Dyadic.votes A s xs g = 8*t) /\
        (Not (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g)) ->
          Dyadic.votes A s xs g < 6*t)) /\
  (19 <= t -> Fintype.card (Prod (Fin (8*t)) (Fin (8*t^2+1))) < 2^t) /\
  (257 <= t -> forall (Y : Type) [Fintype Y] (C : Nat -> ZMod (2^t) -> Law Y)
    (F : List Y -> ZMod (2^t) -> Real),
    (forall ys g, 0 <= F ys g /\ F ys g <= 1) ->
    (forall xs : List (ZMod (2^t)), xs.length = t^2 -> forall g,
      Not (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g)) ->
      1/4 <= FiniteChannel.read C xs F xs.sum - FiniteChannel.read C xs F g) ->
    8*t^2+1 < Fintype.card Y /\ 2^t < 2 * Fintype.card Y)

theorem sharedPeriods_of_test (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (test : exactPeriodTest X p B v x t) :
    sharedPeriods X p B v t := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    refine Exists.elim (Dyadic.shared_sum t ht) fun A h => Exists.intro A ?_
    intro s
    refine And.intro (fun hs => Dyadic.profile_injective A s hs (h s))
      (And.intro (Dyadic.votes_factor A s) ?_)
    intro xs len g
    constructor
    next =>
      intro yes
      have e : xs.sum = g := ZMod.val_injective _ (Fin.ext_iff.mp ((test.1 _ _).1.mp yes))
      subst g
      exact (h s xs len).1
    next =>
      intro no
      exact (h s xs len).2 g (fun e => no ((test.1 _ _).1.mpr (congrArg (periodIndex t) e)))
  next =>
    intro big
    simpa only [Fintype.card_prod, Fintype.card_fin] using width t big
  next =>
    intro big Y _ C F hf gap
    have k := period_gap_cost X p B v x t big test Y C F hf gap
    have a := alphabet t big
    exact And.intro (by omega) k

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- For one fixed Hodge input and observer, retain the shared construction
and both lower bounds at every positive depth. -/
theorem not_hodge_shared_periods (failure : Not HodgeConjecture) :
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
            exactPeriodTest Y q A v x t /\ splitPeriodAgreement Y q A v t /\
            sharedPeriods Y q A v t := by
  refine Exists.elim (not_hodge_split_periods failure) (fun Y hy => ?_)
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
  exact And.intro test (And.intro (h.2.2.2 t pos).2
    (sharedPeriods_of_test Y q A v x t pos test))

end
end LegendreTensor.Hodge
