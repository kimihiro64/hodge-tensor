/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TemplateDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import PeriodTemplates

/-!
# Total block dimension for the actual period characters

Even templates with arbitrary spectrum and Jordan structure must
pay for the number of copies permitted by the joint rank error.
The copy bound holds at every positive length and depth.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel FiniteChannel.Dyadic Matrix.Joint

/-- With a short list, one permitted selection uses every nonempty
type at most r times. The sum counts the dimension of each listed
type once, regardless of how often it is repeated. -/
def responseDimension {t : Nat} (A : Fin (8*t) -> ZMod (2^t)) (s : Nat) : Prop :=
  forall (J : Type) [Fintype J] [DecidableEq J] (d : J -> Nat)
    (T : Templates Complex (Prod (Fin (8*t)) (Fin (8*s+1))) d)
    (S : ZMod (2^t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall x, inClosure T r (S x) (fun i =>
      HSMul.hSMul (response A s i x) (1 : Matrix (Fin m) (Fin m) Complex))) ->
    2^t <= Fintype.card J \/
      (0 < r /\ t^10 <= Finset.univ.sum d /\ m <= Finset.univ.sum d * r /\
      Exists fun x => Exists fun n : Nat => Exists fun b : Fin n -> J =>
        S x n b /\ Finset.univ.sum (fun k => d (b k)) = m /\
        forall j, 0 < d j -> (Finset.univ.filter (fun k => b k = j)).card <= r)

theorem dimension_of_profile {t s : Nat} (hs : 0 < s) (A : Fin (8*t) -> ZMod (2^t))
    (inj : Function.Injective (fun x => fun i => symbol s (A i) x)) :
    responseDimension A s := by
  intro J _ _ d T S m r hm hr h
  have distinguish : Function.Injective (fun x => fun i => response A s i x) := by
    intro x y e
    apply inj
    funext i
    apply ZMod.injective_stdAddChar
    have eq := congrFun e (i, Fin.mk 1 (by omega : 1 < 8*s+1))
    simpa only [response, pow_one] using eq
  have cost := dimension_cost T S (fun x i => response A s i x) distinguish h
  rw [ZMod.card] at cost
  rcases cost with plenty | limited
  next => exact Or.inl plenty
  next =>
    have pos : 0 < r := by
      by_contra! no
      have e := Nat.eq_zero_of_le_zero no
      have w := limited.1
      rw [e, mul_zero] at w
      omega
    exact Or.inr (And.intro pos (And.intro
      (Nat.le_of_mul_le_mul_right (hr.trans limited.1) pos) limited))

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- Keep the scalar expansion, the vote gap, the unrestricted dimension
price and the first-frequency deficit on one shared family. -/
def dimensionPeriods (v : hodgeClasses Rat X p) (t : Nat) : Prop :=
  Exists fun A : Fin (8*t) -> ZMod (2^t) =>
    forall (s : Nat) (hs : 0 < s),
      (Exists fun R : Prod (Fin (8*t)) (Fin (8*s+1)) -> ZMod (2^t) -> Complex =>
        forall (xs : List (ZMod (2^t))) (g : ZMod (2^t)),
          Finset.univ.sum (fun i => (xs.map (response A s i)).prod * R i g) =
            (votes A s xs g : Complex)) /\
      (forall xs : List (ZMod (2^t)), xs.length = s -> forall g : ZMod (2^t),
        (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g) ->
          votes A s xs g = 8*t) /\
        (Not (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g)) ->
          votes A s xs g < 6*t)) /\
      responseDimension A s /\
      (2 <= t -> s <= t^2 + 1 ->
        powerTemplateCost (t := t) hs (fun z => ZMod.stdAddChar z) (response A s))

set_option maxHeartbeats 1000000 in
-- The family works at all lengths while only the deficit needs the length bound.
theorem dimensionPeriods_of_shared (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (test : exactPeriodTest X p B v x t)
    (shared : sharedPeriods X p B v t) : dimensionPeriods X p B v t := by
  refine Exists.elim shared.1 fun A h => Exists.intro A ?_
  intro s hs
  have cost := (h s).2.2
  refine And.intro (votes_response A s) (And.intro cost
    (And.intro (dimension_of_profile hs A ((h s).1 hs)) ?_))
  intro ht len
  refine cost_of_votes ht hs len A ?_ (fun z => ZMod.stdAddChar z) ZMod.injective_stdAddChar
  intro xs n
  refine And.intro ((cost xs n xs.sum).1 ((test.1 _ _).1.mpr rfl)) ?_
  intro g ne
  refine (cost xs n g).2 ?_
  intro yes
  exact ne (ZMod.val_injective _ (Fin.ext_iff.mp ((test.1 _ _).1.mp yes)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- For one fixed Hodge input and observer, bound the cost of arbitrary
complex block types used to realize the shared Fourier test. -/
theorem not_hodge_period_dimension (failure : Not HodgeConjecture) :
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
            sharedPeriods Y q A v t /\ dimensionPeriods Y q A v t := by
  refine Exists.elim (not_hodge_period_templates failure) (fun Y hy => ?_)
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
  have shared := (h.2.2.2 t pos).2.2.1
  exact And.intro test (And.intro (h.2.2.2 t pos).2.1 (And.intro shared
    (dimensionPeriods_of_shared Y q A v x t test shared)))

end
end LegendreTensor.Hodge
