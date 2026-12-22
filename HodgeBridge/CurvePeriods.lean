/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredSlots
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CurvePrice

/-!
# Degeneration along the line of the two filtered representatives

Pass both representatives through the same scalar parameter and use
a linear functional nonzero on their comparison. A moving grid realizes
all the responses without retaining even one filtered readout. Its
degree cost is too high, even after optimizing over selections.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open FiniteChannel FiniteChannel.Dyadic FiniteChannel.Dyadic.Plane Matrix.Joint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))
    {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- One parameter on the common line of the filtered pair. -/
def pairParameter (u l : FilteredSource X p) (f : Module.Dual Complex (PairTarget X p))
    (z : ZMod (2^t)) : Complex :=
  f (HSMul.hSMul (z.val : Complex) (filteredOutput X p u l))

omit [IsProjective X.hom] in
theorem pair_parameter (u l : FilteredSource X p)
    (nz : Not (filteredOutput X p u l = 0)) (t : Nat) :
    Exists fun f : Module.Dual Complex (PairTarget X p) =>
      Function.Injective (pairParameter (t := t) X p u l f) /\
      forall z : ZMod (2^t), Exists fun s => Exists fun v =>
        filteredOutput X p s v = HSMul.hSMul (z.val : Complex) (filteredOutput X p u l) := by
  let W := filteredOutput X p u l
  let Z := (Bot.bot : Submodule Complex (PairTarget X p))
  refine Exists.elim (Submodule.exists_le_ker_of_notMem
    (show Not (Membership.mem Z W) from fun e => nz (by simpa [Z] using e)))
    fun f hf => Exists.intro f (And.intro ?_ ?_)
  next =>
    have pos : Not (f W = 0) := fun e => hf.1 (LinearMap.mem_ker.mpr e)
    intro x y e
    unfold pairParameter at e
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    have same : (x.val : Complex) = y.val := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((x.val : Complex) - y.val) * f W = 0 by
        rw [sub_mul, e, sub_self])).resolve_right pos
    exact ZMod.val_injective _ (by exact_mod_cast same)
  next =>
    intro z
    let F := filteredToDeRhamCohomology X p (2*p : Nat)
    have lift (a : FilteredSource X p) :
        Exists fun b => F b = HSMul.hSMul (z.val : Complex) (F a) :=
      hodgeFiltration_complex_smul_mem X p (2*p : Nat) (z.val : Complex)
        (show Membership.mem (hodgeFiltration X p (2*p : Nat)) (F a) from Exists.intro a rfl)
    exact Exists.elim (lift u) fun s hs => Exists.elim (lift l) fun v hv =>
      Exists.intro s (Exists.intro v (Prod.ext hs hv))

/-- One chart contains all the scalar targets in closure, while the
starting block admits no intertwining readout for the filtered pair,
even after clearing the denominator. -/
def curveFamily (v : hodgeClasses Rat X p) (a : Fin (8*t) -> K)
    (A : Fin (8*t) -> ZMod (2^t)) : Prop :=
  let m := t^10 * 2^t
  forall D : Nat, 0 < D ->
    Exists fun w : hodgeClasses Rat X p => Exists fun u : FilteredSource X p =>
    Exists fun l : FilteredSource X p =>
    HSMul.hSMul D w.val = v.val /\ filteredPair X p w u l /\
    filteredPair X p v (HSMul.hSMul D u) (HSMul.hSMul D l) /\
    Exists fun f : Module.Dual Complex (PairTarget X p) =>
      let x := pairParameter (t := t) X p u l f
      Function.Injective x /\
      (forall z : ZMod (2^t), Exists fun s => Exists fun h =>
        filteredOutput X p s h = HSMul.hSMul (z.val : Complex) (filteredOutput X p u l)) /\
      Exists fun b : Fin m -> Complex => Exists fun P : Letter t K -> Polynomial Complex =>
        Function.Injective b /\
        (forall i, (P i).natDegree <= 2^t) /\
        (forall z i, (P i).eval (x z) = response A (Fintype.card K) i z) /\
        gridBill a A (gridBlock b P) /\
        forall z,
          let R := fun i => response A (Fintype.card K) i z
          Not (readsPair X p u l (gridBlock b P) oneGrid m R) /\
          Not (readsPair X p (HSMul.hSMul D u) (HSMul.hSMul D l) (gridBlock b P) oneGrid m R)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
-- Specialize the grid and the dual obstruction to the same filtered coordinates.
theorem curve_family (v : hodgeClasses Rat X p) (nz : Not (v.val = 0))
    (read : fullRankReadings X p v) (a : Fin (8*t) -> K) (A : Fin (8*t) -> ZMod (2^t))
    (ht : 2 <= t) (size : 8*t < Fintype.card K) (sel : selectedPrice a A) :
    curveFamily X p v a A := by
  unfold curveFamily
  intro m D pos
  refine Exists.elim (read D pos) fun w hw => Exists.elim hw fun u hu =>
    Exists.elim hu fun l hl => ?_
  have nw : Not (w.val = 0) := by
    intro e
    exact nz (hl.1.symm.trans (by rw [e, smul_zero]))
  have small := output_nonzero X p w u l nw hl.2.1
  have big := output_nonzero X p v _ _ nz hl.2.2.1
  refine Exists.intro w (Exists.intro u (Exists.intro l
    (And.intro hl.1 (And.intro hl.2.1 (And.intro hl.2.2.1 ?_)))))
  refine Exists.elim (pair_parameter X p u l small t) fun f hf => Exists.intro f ?_
  intro x
  have trial := grid_trial ht size sel x hf.1
  refine Exists.elim trial fun b hb => Exists.elim hb fun P hp => ?_
  refine And.intro hf.1 (And.intro hf.2 (Exists.intro b (Exists.intro P
    (And.intro hp.1 (And.intro hp.2.1 (And.intro hp.2.2.1 (And.intro hp.2.2.2.1 ?_)))))))
  intro z R
  have none (g h : FilteredSource X p) (e : Not (filteredOutput X p g h = 0)) :
      Not (readsPair X p g h (gridBlock b P) oneGrid m R) := by
    intro yes
    have shared := (readsPair_iff X p g h e (gridBlock b P) oneGrid m R).mp yes
    refine Exists.elim shared fun j hj => Exists.elim hj.2 fun q hq => ?_
    cases j
    exact hq.1 (hp.2.2.2.2 z q hq.2)
  exact And.intro (none u l small) (none _ _ big)

/-- The cost comparison and the exact test concern one set of labels. -/
def curvePeriods (v : hodgeClasses Rat X p) (x : PeriodDomain X p) (t : Nat) : Prop :=
  Exists fun q : Nat => Exists fun prime : Nat.Prime q =>
    letI : Fact (Nat.Prime q) := Fact.mk prime
    8*t < q /\ q <= 16*t /\
    Exists fun a : Fin (8*t) -> ZMod q =>
    Exists fun A : Fin (8*t) -> ZMod (2^t) =>
    Exists fun R : Letter t (ZMod q) -> ZMod (2^t) -> Complex =>
      (forall (y : Msg t (ZMod q)) w g,
        score a A R y w g = periodNorm X p v x t (periodIndex t (y w)) (periodIndex t g) /\
        (score a A R y w g = 1 <->
          cycleMatch X p B v t (periodIndex t (y w)) (periodIndex t g))) /\
      actualPrice a A /\ repeatedPrice a A /\ selectedPrice a A /\
      filteredPrice X p v a A /\ (2 <= t -> curvePrice a A /\ curveFamily X p v a A)

set_option maxHeartbeats 1300000 in
/-- Keep the selected comparison, the trial and the capacity test on one family. -/
theorem curve_of_exchange (v : hodgeClasses Rat X p) (x : PeriodDomain X p)
    (t : Nat) (ht : 0 < t) (nz : Not (v.val = 0)) (read : fullRankReadings X p v)
    (h : exchangePeriods X p B v x t) : curvePeriods X p B v x t := by
  refine Exists.elim h.2 fun q hq => Exists.elim hq fun prime data => ?_
  let _ : Fact (Nat.Prime q) := Fact.mk prime
  refine Exists.elim data.2.2 fun a ha => Exists.elim ha fun A hA => ?_
  refine Exists.elim hA fun R hR => ?_
  have size : 8*t < Fintype.card (ZMod q) := by rw [ZMod.card]; exact data.1
  have price := support_price ht size hR.2.2.2.2
  have separate := distinct_responses hR.1
  have lower := actual_price a A separate
  have limit := filtered_price X p v nz read a A separate
  have high : Fintype.card (ZMod q) <= 16*t := by rw [ZMod.card]; exact data.2.1
  have action (h2 : 2 <= t) : curvePrice a A /\ curveFamily X p v a A :=
    And.intro (curve_price a A separate h2 high)
      (curve_family X p v nz read a A h2 size (selected_price price))
  exact Exists.intro q (Exists.intro prime (And.intro data.1 (And.intro data.2.1
    (Exists.intro a (Exists.intro A (Exists.intro R (And.intro hR.2.1
      (And.intro lower (And.intro (repeated_price lower)
        (And.intro (selected_price price) (And.intro limit action)))))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- At every depth at least two the same observer yields the moving grid. -/
theorem not_hodge_curve_periods (failure : Not HodgeConjecture) :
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
            exactPeriodTest Y q A v x t /\ curvePeriods Y q A v x t := by
  refine Exists.elim (not_hodge_period_exchange failure) (fun Y hy => ?_)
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
  have nz := nonzero_of_exact Y q A v x (h.2.2.2 1 (by decide)).1
  have price := curve_of_exchange Y q A v x t pos nz hv.1 all.2.2.2.2.2
  exact And.intro test price

end
end LegendreTensor.Hodge
