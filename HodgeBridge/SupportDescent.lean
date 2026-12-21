/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BettiContraction
import ComponentPurity
import ConjugateCycles

/-!
# Descent by restriction to component complements

Only kernels of restriction are used. The representatives on the open
complements may depend on the component. The ambient homology class
is common to all components.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular Module

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

/-- A rational homology class with a representative off the component. -/
def offComponent (x : X.left) (b : PeriodDomain X p) : Prop :=
  let P := supportPair X (cycleComponentAnalyticClosedSupport X x)
  Exists fun d : Homology Rat P.snd (2*p) => homologyMap Rat (2*p) P.hom d = b

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1900000 in
/-- One normalized period detects the entire relative projection. -/
theorem componentPeriod_zero_iff (x : X.left) (hx : Order.coheight x = p)
    (b : PeriodDomain X p) :
    componentPeriod X p x hx b = 0 <-> offComponent X p x b := by
  let Z := cycleComponentAnalyticClosedSupport X x
  let P := supportPair X Z
  let n := 2*p
  change _ <-> Exists fun d : Homology Rat P.snd n => homologyMap Rat n P.hom d = b
  rw [<- relativeProjection_eq_zero_iff P n b, <- supportedEvaluation_vanishes_iff X Z n b]
  constructor
  next =>
    intro zero a
    refine Exists.elim (supported_component_multiple X x hx a) (fun k h => ?_)
    refine Exists.elim h (fun l hl => ?_)
    let u := cycleComponentSupportedInjectiveClass X x hx
    let q := (relativeHomologyProjection Rat P n).hom b
    let F := supportedFunctional X Z n
    let ev := fun f : Dual Rat (RelativeHomology Rat P n) => f q
    have eq := (map_zsmul F k a).symm.trans ((congrArg F hl.2).trans (map_zsmul F l u))
    have hq := congrArg ev eq
    change F u q = 0 at zero
    change HSMul.hSMul k (F a q) = HSMul.hSMul l (F u q) at hq
    rw [zero, smul_zero, <- Int.cast_smul_eq_zsmul Rat] at hq
    exact (smul_eq_zero.mp hq).resolve_left (Int.cast_ne_zero.mpr hl.1)
  next => exact fun h => h (cycleComponentSupportedInjectiveClass X x hx)

set_option maxHeartbeats 1400000 in
/-- A full Hodge criterion in terms of lifts to open complements. -/
theorem hodge_iff_complement_lifts :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (b : PeriodDomain Y q),
        (forall x : Y.left, Order.coheight x = q -> offComponent Y q x b) ->
        forall h : hodgeClasses Rat Y q, rationalPeriod Y q h.val b = 0 := by
  rw [hodge_iff_component_periods]
  constructor
  next =>
    intro h Y _ _ _ q b lifts
    exact h Y q b (fun x hx => (componentPeriod_zero_iff Y q x hx b).mpr (lifts x hx))
  next =>
    intro h Y _ _ _ q b zero
    exact h Y q b (fun x hx => (componentPeriod_zero_iff Y q x hx b).mp (zero x hx))

/-- Restriction expressed against all homology classes of the complement. -/
def complementPeriods (x : X.left) :
    HomQ (AmbientClass X (2*p)) (Dual Rat (Homology Rat
      (supportPair X (cycleComponentAnalyticClosedSupport X x)).snd (2*p))) :=
  let P := supportPair X (cycleComponentAnalyticClosedSupport X x)
  (homologyMap Rat (2*p) P.hom).dualMap.comp (rationalPeriod X p)

set_option maxRecDepth 3500 in
theorem complementPeriods_component (x : X.left) (hx : Order.coheight x = p) :
    complementPeriods X p x (cycleComponentSheafClass X x hx) = 0 := by
  let P := supportPair X (cycleComponentAnalyticClosedSupport X x)
  apply LinearMap.ext
  intro d
  let b := homologyMap Rat (2*p) P.hom d
  let ev := fun f : Dual Rat (PeriodDomain X p) => f b
  exact (congrArg ev (rationalPeriod_component X p x hx)).trans
    ((componentPeriod_zero_iff X p x hx b).mpr (Exists.intro d rfl))

/-- Two-adic evaluation at one rational homology class. -/
def periodAtTwo (b : PeriodDomain X p) :=
  LinearMap.baseChange (Padic 2)
    ((Dual.eval Rat (PeriodDomain X p) b).comp (rationalPeriod X p))

theorem periodAtTwo_apply (b : PeriodDomain X p) (v : AmbientClass X (2*p)) :
    periodAtTwo X p b (twoMap _ v) = twoMap Rat (rationalPeriod X p v b) :=
  LinearMap.baseChange_tmul _ _ _

set_option maxHeartbeats 1400000 in
/-- Restriction to the open complement suffices to compute evaluation
at every class lifted from that complement, also after scalar extension. -/
theorem periodAtTwo_zero (x : X.left) (b : PeriodDomain X p)
    (lift : offComponent X p x b) (v : Two (AmbientClass X (2*p)))
    (zero : LinearMap.baseChange (Padic 2) (complementPeriods X p x) v = 0) :
    periodAtTwo X p b v = 0 := by
  refine Exists.elim lift (fun d hd => ?_)
  let P := supportPair X (cycleComponentAnalyticClosedSupport X x)
  let e := Dual.eval Rat (Homology Rat P.snd (2*p)) d
  have eq : (Dual.eval Rat (PeriodDomain X p) b).comp (rationalPeriod X p) =
      e.comp (complementPeriods X p x) := by
    rw [<- hd]
    rfl
  rw [periodAtTwo, eq, LinearMap.baseChange_comp, LinearMap.comp_apply, zero, map_zero]

/-- One rational homology class admitting a representative in each
individual complement. -/
def liftsEverywhere (b : PeriodDomain X p) : Prop :=
  forall x : X.left, Order.coheight x = p -> offComponent X p x b

set_option maxHeartbeats 1400000 in
/-- A single common rational observer suffices at fixed X and p. -/
theorem algebraic_iff_lift_tests (v : AmbientClass X (2*p)) :
    Membership.mem (algebraicCycleClassSpan X p) v <->
      forall b : PeriodDomain X p, liftsEverywhere X p b -> rationalPeriod X p v b = 0 := by
  let C := algebraicCycleClassSpan X p
  let L := rationalPeriod X p
  have finite : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  constructor
  next =>
    intro alg b lift
    refine Exists.elim ((algebraic_iff_finite_period_test X p v).mp alg) (fun s hs => ?_)
    exact hs b (fun i _ =>
      (componentPeriod_zero_iff X p i.val i.property b).mpr (lift i.val i.property))
  next =>
    intro h
    have eq : (C.map L).dualCoannihilator.dualAnnihilator = C.map L :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    have mem : Membership.mem (C.map L) (L v) := by
      rw [<- eq, Submodule.mem_dualAnnihilator]
      intro b hb
      apply h b
      intro x hx
      apply (componentPeriod_zero_iff X p x hx b).mp
      apply cycle_period_zero X p b _ x hx
      intro c
      exact (Submodule.mem_dualCoannihilator _).mp hb (L c.val)
        (Submodule.mem_map.mpr (Exists.intro c.val (And.intro c.property rfl)))
    refine Exists.elim (Submodule.mem_map.mp mem) (fun w hw => ?_)
    have inj : Function.Injective L := (periodEquiv X (2*p)).injective
    rw [<- inj hw.2]
    exact hw.1

/-- The common observer forbids a strict rank gain for every
admissible reinsertion subspace, at every tensor length. -/
theorem no_gain_of_lifts (b : PeriodDomain X p) (lift : liftsEverywhere X p b)
    (v : AmbientClass X (2*p)) (norm : rationalPeriod X p v b = 1)
    (K : Submodule Rat (PeriodDomain X p))
    (branch : Membership.mem K b \/ (forall k : K, rationalPeriod X p v k.val = 0)) :
    Not (contractionGap (algebraicCycleClassSpan X p) (rationalPeriod X p) K b v) := by
  apply no_contractionGap _ _ _ _ _ norm _ branch
  intro c
  exact (algebraic_iff_lift_tests X p c.val).mp c.property b lift

end
end LegendreTensor.Hodge
