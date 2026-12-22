/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SphereTest

/-!
# Excluding Zariski lifts and selecting one algebraic level
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (D : Closeds X.left)
    (U V : Opens (TopCat.of (ComplexPoint X))) (t q : ContinuousMap V (ProbeSpace p))

variable (eps : Real) (fit : sphereFit X p U V t q eps)
    (levels : forall i, closedLevels X V (fun y => q y i))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
include levels fit in
/-- A surviving unit cannot come from any Zariski open inside this
analytic union. The exclusion need not be in general position. -/
theorem sphere_excludes (reach : outside X D <= Max.max V U)
    (v : AmbientClass X (2*p)) (quiet : transitionOnly p U V (onUnion X p U V v))
    (x : PeriodDomain X p) (silent : silentObserver X p hp x)
    (unit : rationalPeriod X p v x = 1) :
    Not (representedIn (2*p) (outside X D) Top.top x) := by
  intro lift
  refine Exists.elim lift fun i hi => Exists.elim hi fun u hu => ?_
  let gap := sphereFit.gap X p U V t q eps fit
  apply silent.2
  refine Exists.intro D (Exists.intro u (And.intro hu (Exists.intro U (Exists.intro V
    (Exists.intro reach (Exists.intro q (And.intro levels (Exists.intro {0}
      (And.intro isCompact_singleton (Exists.intro gap ?_))))))))))
  intro z hz zero
  let d := openHomologyMap (2*p) reach u
  have small : Norm.norm (0 : ProbeSpace p) < eps := by rw [norm_zero]; exact fit.1
  have kill := sphere_detects X p hp U V t q eps fit 0 small
    (fun y h => gap _ h (subset_closure (Set.mem_range_self y))) z d hz zero
  rw [kill] at hz
  have eq : openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d = x :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) reach le_top) u).symm.trans hu
  have lose := transitionOnly.zero p hp U V _ quiet d hz
  exact one_ne_zero (unit.symm.trans ((congrArg (rationalPeriod X p v) eq.symm).trans lose))

set_option maxHeartbeats 1300000 in
/-- The original whole-overlap approximation is a special case. -/
theorem tube_excludes (reach : outside X D <= Max.max V U)
    (tube : normalTube X p U V t) (reg : fromSections X V p q)
    (slack : normalSlack X p U V t q eps)
    (v : AmbientClass X (2*p)) (quiet : transitionOnly p U V (onUnion X p U V v))
    (x : PeriodDomain X p) (silent : silentObserver X p hp x)
    (unit : rationalPeriod X p v x = 1) :
    Not (representedIn (2*p) (outside X D) Top.top x) :=
  sphere_excludes X p hp D U V t q eps (sphereFit.of_slack X p U V t q eps tube slack)
    (sectionTuple_levels X V p q reg) reach v quiet x silent unit

set_option maxHeartbeats 1300000 in
include levels fit in
/-- If the missing set is deep, a silent unit pays on the missing set
itself. In particular its depth cannot be strictly greater than p. -/
theorem excluded_component (depth : codimAtLeast X p D) (reach : outside X D <= Max.max V U)
    (v : AmbientClass X (2*p)) (quiet : transitionOnly p U V (onUnion X p U V v))
    (x : PeriodDomain X p) (silent : silentObserver X p hp x)
    (unit : rationalPeriod X p v x = 1) :
    Not (codimAtLeast X (p+1) D) /\
    Exists fun z : X.left => Membership.mem (D : Set X.left) z /\
      Exists fun h : Order.coheight z = p => Not (componentPeriod X p z h x = 0) /\
        scalarRepair X p x /\ patchSaving X p x := by
  have no := sphere_excludes X p hp D U V t q eps fit levels reach v quiet x silent unit
  refine Exists.elim (detect_inside X p D depth x no) fun z hz =>
    Exists.elim hz.2 fun h hit => And.intro ?_ ?_
  next =>
    intro deep
    have bad := deep z hz.1
    rw [h] at bad
    exact (Nat.not_succ_le_self p) (ENat.natCast_le_natCast.mp bad)
  next =>
    have pay := (price_component X p x z h hit).2
    exact Exists.intro z (And.intro hz.1 (Exists.intro h (And.intro hit
      (And.intro pay (scalarRepair.saving X p x pay)))))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4500 in
include hp levels fit in
/-- Choose one shift before any observer. No approximation bound
outside the chosen sphere enters the comparison of readings. -/
theorem sphere_charges (depth : codimAtLeast X 1 D)
    (reach : outside X D <= Max.max V U) :
    Exists fun a : ProbeSpace p =>
      let Z := levelClosure X p V q a
      Norm.norm a < eps /\ codimAtLeast X p Z /\ codimAtLeast X (p+1) (Min.min D Z) /\
      forall F, transitionOnly p U V F -> forall d, Not (F d = 0) ->
        chargedCut X p D
          (openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d) Z := by
  refine Exists.elim (dense_proper_levels X V p q D depth levels 0 eps fit.1) fun a ha => ?_
  have small : Norm.norm a < eps := by
    simpa only [Metric.mem_ball, dist_zero_right] using ha.2
  have safe (y) : Not (overlapTuple X p V q U y = a) := by
    intro eq
    have bad := fit.2.1 y
    rw [eq] at bad
    exact (not_le_of_gt small) bad
  refine Exists.intro a (And.intro small (And.intro ha.1.1 (And.intro ha.1.2 ?_)))
  intro F quiet d nz
  let Z := levelClosure X p V q a
  let x := openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d
  have no : Not (Membership.mem (outsideImage X p Z) x) := by
    intro off
    refine Exists.elim (match_from_union p hp U V d) fun b hb => ?_
    have zero := sphere_detects X p hp U V t q eps fit a small safe b d hb
      (puncture_zero X p hp U V q b d hb D reach a safe ha.1.2 (Exists.intro le_top off))
    rw [zero] at hb
    exact nz (transitionOnly.zero p hp U V F quiet d hb)
  refine Exists.elim (detect_inside X p Z ha.1.1 x (fun h => no h.choose_spec))
    fun z hz => Exists.elim hz.2 fun h hit => ?_
  have out : Not (Membership.mem (D : Set X.left) z) := by
    intro inside
    have deep := ha.1.2 z (And.intro inside hz.1)
    rw [h] at deep
    exact (Nat.not_succ_le_self p) (ENat.natCast_le_natCast.mp deep)
  have price := price_component X p x z h hit
  exact And.intro no (And.intro ha.1.1 (And.intro ha.1.2 (Exists.intro z
    (And.intro hz.1 (And.intro out (Exists.intro h (And.intro hit (And.intro price.1
      (And.intro price.2 (scalarRepair.saving X p x price.2))))))))))

end
end LegendreTensor.Hodge
