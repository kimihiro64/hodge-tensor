/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.Agreement
import PeriodCharacters

/-!
# A separated comparison with constant error on the Hodge period labels

The score also gives the rank fraction of a diagonal test on a space
of dimension t. The comparison has full access to each input label.
It gives no bound on the geometric cost of reading that label.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

/-- The same rational score controls the scalar approximation, the
block rank on each pair and the total error after taking powers. -/
def periodAgreement (v : hodgeClasses Rat X p) (t : Nat) : Prop :=
  Exists fun W : Fin (2^t) -> Fin t -> Fin 16 =>
  Exists fun S : Matrix (Fin (2^t)) (Fin (2^t)) Rat =>
  Exists fun U : Matrix (Fin (2^t)) (Prod (Fin t) (Fin 16)) Complex =>
  Exists fun V : Matrix (Prod (Fin t) (Fin 16)) (Fin (2^t)) Complex =>
    Fintype.card (Prod (Fin t) (Fin 16)) = t * 16 /\
    (7 <= t -> t * 16 < 2^t) /\
    (forall i j,
      (U * V) i j = (S i j : Complex) /\
      S i j = (Matrix.diagonal (fun k =>
        if W i k = W j k then (1:Rat) else 0)).rank / (t:Rat) /\
      (cycleMatch X p B v t i j -> S i j = 1) /\
      (Not (cycleMatch X p B v t i j) -> 0 <= S i j /\ S i j < 1/2)) /\
    (forall i, (Finset.univ.erase i).sum (fun j => S i j ^ (2*t)) <= (1/2:Rat)^t) /\
    (Matrix.of fun i j => ((S i j ^ (2*t):Rat):Complex)).rank = 2^t

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3600 in
theorem agreement_of_exact_test (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (pos : 0 < t) (test : exactPeriodTest X p B v x t) :
    periodAgreement X p B v t := by
  refine Exists.elim (Matrix.exists_agreement_code t) (fun W far => ?_)
  let S : Matrix (Fin (2^t)) (Fin (2^t)) Rat := Matrix.of fun i j =>
    ((Finset.univ.filter fun k => W i k = W j k).card : Rat) / (t:Rat)
  refine Exists.elim (Matrix.agreement_factor W Complex) (fun U hu => Exists.elim hu (fun V hv => ?_))
  refine Exists.intro W (Exists.intro S (Exists.intro U (Exists.intro V ?_)))
  refine And.intro (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    (And.intro Matrix.agreement_width_lt (And.intro ?_ (And.intro
      (Matrix.agreement_amplified W pos far) (Matrix.agreement_power_rank W pos far))))
  intro i j
  unfold S
  rw [Matrix.of_apply, hv, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Matrix.agreement_rank W i j]
  refine And.intro rfl (And.intro rfl (And.intro ?_ ?_))
  next =>
    intro yes
    have e := (test.1 i j).1.mp yes
    subst j
    simp [pos.ne']
  next =>
    intro no
    have ne : Not (i = j) := fun e => no ((test.1 i j).1.mpr e)
    refine And.intro (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    have tp : (0:Rat) < (t:Rat) := by exact_mod_cast pos
    rw [Rat.div_lt_iff tp, div_mul_eq_mul_div, one_mul,
      Rat.lt_div_iff (by norm_num : (0:Rat) < 2), mul_comm]
    exact_mod_cast far i j ne

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- For one fixed Hodge input and observer, retain the exact cost
comparison and the approximation at every positive depth. -/
theorem not_hodge_period_agreement (failure : Not HodgeConjecture) :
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
            exactPeriodTest Y q A v x t /\ periodAgreement Y q A v t := by
  refine Exists.elim (not_hodge_exact_period_tests failure) (fun Y hy => ?_)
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
  have test := h.2.2.2 t
  exact And.intro test (agreement_of_exact_test Y q A v x t pos test)

end
end LegendreTensor.Hodge
