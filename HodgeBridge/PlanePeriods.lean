/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.PlaneReadout
import PeriodDimension

/-!
# Controlled addition from the actual dyadic period comparisons

One test per slope suffices. The scalar formula stays factored until
the price of expansion is counted. The rank obstruction still applies
to a separated factorization of the whole comparison.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel.Dyadic

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The same row factors give the period table, controlled addition
and the two prices for replacing all scalar responses by blocks. -/
def readPeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat)
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : Fin (8 * t) -> K) : Prop :=
  let s := Fintype.card K
  (forall w, Function.Injective (fun u : Prod (Fin (8 * t)) K => address a w u.1 u.2)) /\
  Exists fun A : Fin (8 * t) -> ZMod (2 ^ t) =>
    responseDimension A s /\
    (forall hs : 0 < s, 2 <= t -> s <= t^2 + 1 ->
      powerTemplateCost (t := t) hs (fun z => ZMod.stdAddChar z) (response A s)) /\
    Exists fun R : Prod (Fin (8 * t)) (Fin (8 * s + 1)) -> ZMod (2 ^ t) -> Complex =>
    forall y : Prod K K -> ZMod (2 ^ t),
      (forall w g,
        score a A R y w g = periodNorm X p v x t (periodIndex t (y w)) (periodIndex t g) /\
        (score a A R y w g = 1 <->
          cycleMatch X p B v t (periodIndex t (y w)) (periodIndex t g)) /\
        score a A R y w g =
          Finset.univ.sum (fun b : Fin (8 * t) -> Fin (8 * s + 1) =>
            Finset.univ.prod fun i =>
              ((row a y w i).map (response A s (i,b i))).prod * R (i,b i) g)) /\
      forall f b, Finset.univ.toList.foldr (shiftAt (score a A R y)) f b = f (b + y)

set_option maxHeartbeats 1100000 in
theorem readPeriods_of_test (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (test : exactPeriodTest X p B v x t)
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : Fin (8 * t) -> K)
    (ha : Function.Injective a) : readPeriods X p B v x t K a := by
  let s := Fintype.card K
  have pos : 0 < s := Fintype.card_pos
  refine And.intro (disjoint_reads a ha) ?_
  refine Exists.elim (shared_rows t ht) fun A ok => Exists.intro A ?_
  have gap := votes_of_rows ok s
  refine And.intro (dimension_of_profile pos A (profile_injective A s pos gap)) ?_
  refine And.intro (fun hs h len => cost_of_votes h hs len A gap
    (fun z => ZMod.stdAddChar z) ZMod.injective_stdAddChar) ?_
  refine Exists.elim (exact_score a A ok) fun R hr => Exists.intro R ?_
  intro y
  refine And.intro ?_ (controlled_add y _ (hr y))
  intro w g
  have e : periodIndex t (y w) = periodIndex t g <-> y w = g :=
    Iff.intro (fun h => ZMod.val_injective _ (Fin.ext_iff.mp h)) (congrArg (periodIndex t))
  have eq := test.1 (periodIndex t (y w)) (periodIndex t g)
  refine And.intro ?_ (And.intro ?_ (score_expansion a A R y w g))
  next => simp only [hr y w g, eq.2, e]
  next =>
    rw [hr y w g, eq.1, e]
    by_cases same : y w = g <;> simp [same]

/-- Bound storage, the local widths per proposed label, and the
number of choices in the fully distributed expansion. -/
def planePeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  Exists fun q : Nat => Exists fun prime : Nat.Prime q =>
    letI : Fact (Nat.Prime q) := Fact.mk prime
    let s := Fintype.card (ZMod q)
    8 * t < q /\ q <= 16 * t /\
    Fintype.card (Sum (Prod (Fin (8 * t)) (ZMod q)) (Prod (ZMod q) (ZMod q))) <= 384*t^2 /\
    Fintype.card (Prod (Fin (8 * t)) (Fin (8*s+1))) <= 1032*t^2 /\
    (19 <= t -> Fintype.card (Prod (Fin (8 * t)) (Fin (8*s+1))) < 2 ^ t) /\
    Fintype.card (Fin (8 * t) -> Fin (8*s+1)) = (8*q+1)^(8 * t) /\
    Exists fun a : Fin (8 * t) -> ZMod q => readPeriods X p B v x t (ZMod q) a

theorem planePeriods_of_test (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (test : exactPeriodTest X p B v x t) :
    planePeriods X p B v x t := by
  refine Exists.elim (plane_size t ht) fun q h => Exists.elim h fun prime result => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim result.2.2 fun a r => ?_
  refine Exists.intro q (Exists.intro prime (And.intro result.1 (And.intro result.2.1 ?_)))
  refine And.intro r.2.1 (And.intro r.2.2.1 (And.intro ?_ (And.intro r.2.2.2 ?_)))
  next => exact fun high => lt_of_le_of_lt r.2.2.1 (local_saving t high)
  next => exact Exists.intro a (readPeriods_of_test X p B v x t ht test (ZMod q) a r.1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- A counterexample gives all depths on the same observer. At each
depth the exact period test admits a disjoint, factored evaluation. -/
theorem not_hodge_plane_periods (failure : Not HodgeConjecture) :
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
            sharedPeriods Y q A v t /\ dimensionPeriods Y q A v t /\
            planePeriods Y q A v x t := by
  refine Exists.elim (not_hodge_period_dimension failure) (fun Y hy => ?_)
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
  have all := (h.2.2.2 t pos).2
  exact And.intro test (And.intro all.1 (And.intro all.2.1
    (And.intro all.2.2 (planePeriods_of_test Y q A v x t pos test))))

end
end LegendreTensor.Hodge
