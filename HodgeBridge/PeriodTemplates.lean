/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TemplatePacking
import SharedPeriods

/-!
# Common templates for the local Fourier factors

At quadratic length the rank error is allowed on one common subspace.
The determinant test remains valid through Zariski closure. A short
list must have a type with substantial dimension outside the ordinary
eigenspaces of the alphabet at the first frequency.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel FiniteChannel.Dyadic Matrix.Joint

private theorem distance {t s : Nat} (hs : 0 < s) (A : Fin (8*t) -> ZMod (2^t))
    (gap : forall xs : List (ZMod (2^t)), xs.length = s ->
      votes A s xs xs.sum = 8*t /\
      forall g, Not (xs.sum = g) -> votes A s xs g < 6*t)
    (x y : ZMod (2^t)) (ne : Not (x = y)) :
    Finset.univ.sum (fun i => if symbol s (A i) x = symbol s (A i) y then 1 else 0) <
      6*t := by
  let tail := List.replicate (s-1) (0 : ZMod (2^t))
  have len (z : ZMod (2^t)) : (z :: tail).length = s := by
    simp [tail, Nat.sub_add_cancel hs]
  let g := (y :: tail).sum
  let f := fun (z : ZMod (2^t)) i =>
    accept s (A i) (((z :: tail).map (symbol s (A i))).sum) g
  have point (i : Fin (8*t)) :
      (if symbol s (A i) x = symbol s (A i) y then 1 else 0) + f y i <= f x i + 1 := by
    by_cases h : symbol s (A i) x = symbol s (A i) y
    next =>
      rw [ite_eq_left h]
      simp only [f, List.map_cons, List.sum_cons, h, add_comm 1]
      exact le_rfl
    next =>
      rw [ite_eq_right h, zero_add]
      have u : f y i <= 1 := by
        unfold f accept
        split <;> omega
      omega
  have yes : Finset.univ.sum (f y) = 8*t := (gap _ (len y)).1
  have no : Finset.univ.sum (f x) < 6*t := (gap _ (len x)).2 g (by
    rw [List.sum_cons]
    exact fun e => ne (add_right_cancel (show x + tail.sum = y + tail.sum by
      simpa only [g, List.sum_cons] using e)))
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, yes] at z
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at z
  exact lt_of_le_of_lt (Nat.le_of_add_le_add_right z) no

private theorem room (t s m r : Nat) (ht : 2 <= t) (len : s <= t^2 + 1)
    (hr : t^10 * r <= m) : 16 * Fintype.card (ZMod (8*s+1)) * r <= m := by
  rw [ZMod.card]
  have a : 256 <= t^8 := by simpa using Nat.pow_le_pow_left ht 8
  have b : 4 <= t^2 := by simpa using Nat.pow_le_pow_left ht 2
  apply le_trans _ hr
  apply Nat.mul_le_mul_right
  rw [show t^10 = t^8 * t^2 by ring]
  nlinarith only [len, b, Nat.mul_le_mul_right (t^2) a]

/-- Test the full tuple of powers with the same templates and the same
common error subspace. Only frequency one is used to bound coverage. -/
def powerTemplateCost {t s : Nat} (hs : 0 < s)
    {F : Type} [Field F] (c : ZMod (8*s+1) -> F)
    (L : Prod (Fin (8*t)) (Fin (8*s+1)) -> ZMod (2^t) -> F) : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat)
    (T : Templates F (Prod (Fin (8*t)) (Fin (8*s+1))) d) (m r : Nat),
    forall S : ZMod (2^t) -> Selection J,
    0 < m -> t^10 * r <= m ->
    (forall x, inClosure T r (S x) (fun i => HSMul.hSMul (L i x) (1 : Matrix (Fin m) (Fin m) F))) ->
    let Q : Templates F (Fin (8*t)) d := fun a i => T a (i, Fin.mk 1 (by omega))
    2^t <= Fintype.card J \/
      Exists fun x => Exists fun n : Nat => Exists fun b : Fin n -> J =>
        S x n b /\ Finset.univ.sum (fun k => d (b k)) = m /\
        2 * Finset.univ.sum (fun k => covered Q c (b k)) <= 15*t*m /\
        Exists fun k => 0 < d (b k) /\ 2 * covered Q c (b k) <= 15*t*d (b k)

theorem cost_of_votes {t s : Nat} (ht : 2 <= t) (hs : 0 < s) (len : s <= t^2 + 1)
    (A : Fin (8*t) -> ZMod (2^t))
    (gap : forall xs : List (ZMod (2^t)), xs.length = s ->
      votes A s xs xs.sum = 8*t /\
      forall g, Not (xs.sum = g) -> votes A s xs g < 6*t)
    {F : Type} [Field F] (c : ZMod (8*s+1) -> F) (inj : Function.Injective c) :
    powerTemplateCost (t := t) hs c (fun i x => c (symbol s (A i.1) x) ^ i.2.val) := by
  intro J _ d T m r S hm hr h
  let pick := fun i : Fin (8*t) => (i, Fin.mk 1 (by omega : 1 < 8*s+1))
  let Q : Templates F (Fin (8*t)) d := fun a i => T a (pick i)
  let w := fun x i => symbol s (A i) x
  have sel (x : ZMod (2^t)) :
      inClosure Q r (S x) (fun i => HSMul.hSMul (c (w x i)) (1 : Matrix (Fin m) (Fin m) F)) := by
    simpa only [Q, w, pick, pow_one] using inClosure_select (h x) pick
  have z := packing hm Q c inj w (distance hs A gap) (room t s m r ht len hr) S sel
  rwa [ZMod.card] at z

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- On one list of shared choices, count the scalar terms, test the actual
cycle congruences and constrain the simultaneous realization of the local
factors in exactly that expansion. -/
def templatePeriods (v : hodgeClasses Rat X p) (t : Nat) : Prop :=
  Exists fun A : Fin (8*t) -> ZMod (2^t) =>
    forall (s : Nat) (hs : 0 < s), s <= t^2 + 1 ->
      (Exists fun R : Prod (Fin (8*t)) (Fin (8*s+1)) -> ZMod (2^t) -> Complex =>
        forall (xs : List (ZMod (2^t))) (g : ZMod (2^t)),
          Finset.univ.sum (fun i => (xs.map (response A s i)).prod * R i g) =
            (votes A s xs g : Complex)) /\
      (forall xs : List (ZMod (2^t)), xs.length = s -> forall g : ZMod (2^t),
        (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g) ->
          votes A s xs g = 8*t) /\
        (Not (cycleMatch X p B v t (periodIndex t xs.sum) (periodIndex t g)) ->
          votes A s xs g < 6*t)) /\
      powerTemplateCost (t := t) hs (fun z => ZMod.stdAddChar z) (response A s)

set_option maxHeartbeats 1000000 in
-- Reuse one dependent period test and the same shared family at every length.
theorem templatePeriods_of_shared (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 2 <= t) (test : exactPeriodTest X p B v x t)
    (shared : sharedPeriods X p B v t) : templatePeriods X p B v t := by
  refine Exists.elim shared.1 fun A h => Exists.intro A ?_
  intro s hs len
  have cost := (h s).2.2
  refine And.intro (votes_response A s) (And.intro cost ?_)
  refine cost_of_votes ht hs len A ?_ (fun z => ZMod.stdAddChar z) ZMod.injective_stdAddChar
  intro xs n
  refine And.intro ((cost xs n xs.sum).1 ((test.1 _ _).1.mpr rfl)) ?_
  intro g ne
  refine (cost xs n g).2 ?_
  intro yes
  exact ne (ZMod.val_injective _ (Fin.ext_iff.mp ((test.1 _ _).1.mp yes)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- For one fixed Hodge input and observer, control the template list
for the same scalar response that evaluates the period comparison. -/
theorem not_hodge_period_templates (failure : Not HodgeConjecture) :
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
            sharedPeriods Y q A v t /\ (2 <= t -> templatePeriods Y q A v t) := by
  refine Exists.elim (not_hodge_shared_periods failure) (fun Y hy => ?_)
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
  have shared := (h.2.2.2 t pos).2.2
  exact And.intro test (And.intro (h.2.2.2 t pos).2.1 (And.intro shared
    (fun ht => templatePeriods_of_shared Y q A v x t ht test shared)))

end
end LegendreTensor.Hodge
