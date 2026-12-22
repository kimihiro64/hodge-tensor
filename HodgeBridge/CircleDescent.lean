/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PhaseMargin

/-!
# Dropping an ambient rank by one scalar on the current stratum
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (k : Nat) (A : Closeds X.left) (z : X.left)
    (v : AmbientClass X (2*p))

/-- Data before selecting a regular equation. The samples consist of
finitely many sections evaluated on the whole family of marked circles.
The number of sections can depend on the input. -/
def circleSystem : Prop :=
  Exists fun U : Opens (TopCat.of (ComplexPoint X)) =>
  Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
    outside X A <= Max.max V U /\ transitionOnly p U V (onUnion X p U V v) /\
    Exists fun t : ContinuousMap V Complex =>
    Exists fun w : ContinuousMap V Real =>
    Exists fun move : ContinuousMap (Prod V Complex) V =>
    Exists fun r : Real => diskCollar U V t w move r /\
      (forall y : V, w y = 0 ->
        Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val)) /\
      Exists fun O : X.left.Opens =>
        (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) /\
        Exists fun n : Nat => Exists fun s : Fin n -> LocalSection X O =>
          Not (Membership.mem (closure (convexHull Real (phaseSamples X O V t w r s))) 0)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4500 in
include hp in
/-- Cut within the current component. The old omission A can be
shallow, including at the generic step k = 0. -/
theorem circle_support (hz : Order.coheight z = k) (data : circleSystem X p A z v) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      Exists fun a : SupportedClass X (analyticSupport X (Max.max A D)) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X
          (analyticSupport X (Max.max A D)) (2*p) a = v := by
  refine Exists.elim data fun U hu => Exists.elim hu fun V hv =>
    Exists.elim hv.2.2 fun t ht => Exists.elim ht fun w hw =>
    Exists.elim hw fun move hm => Exists.elim hm fun r hr =>
    Exists.elim hr.2.2 fun O hO => Exists.elim hO.2 fun n hn =>
    Exists.elim hn fun s sep => ?_
  refine Exists.elim (phase_equation X O V hO.1 t w r s sep) fun f hf =>
    Exists.elim hf fun q hq => ?_
  refine Exists.intro (markedCut X V w q) (And.intro
    (marked_proper X z U V t w move r q hr.1 hq.1 hr.2.1 hq.2.1).1
    (And.intro (marked_depth X k z U V t w move r q hr.1 hq.1 hr.2.1 hq.2.1 hz) ?_))
  exact (periods_off_iff X p v _).mp
    (marked_vanish X U V t w move r q hr.1 hq.1 p hp A hv.1 v hv.2.1)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
include hp in
/-- The loss is a strict drop on the image of all ambient periods
from the same open. At the last step the new cut alone supplies a
component and a priced scalar for the original observer. -/
theorem circle_drop (hz : Order.coheight z = k) (data : circleSystem X p A z v)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  refine Exists.elim (circle_support X p hp k A z v hz data) fun D hd => ?_
  let x := patchPush X p A u
  have zero := (periods_off_iff X p v _).mpr hd.2.2
  have no : Not (Membership.mem (outsideImage X p (Max.max A D)) x) :=
    fun h => one_ne_zero (unit.symm.trans (zero _ h))
  have strict : outsideImage X p (Max.max A D) < outsideImage X p A :=
    lt_of_le_not_ge (outsideImage_anti X p le_sup_left)
      (fun back => no (back (show Membership.mem (outsideImage X p A) x from Exists.intro u rfl)))
  refine Exists.intro D (And.intro hd.1 (And.intro hd.2.1 (And.intro zero (And.intro
    (Submodule.finrank_lt_finrank_of_lt strict) ?_))))
  intro last
  have deep := weaken_depth X last.ge hd.2.1
  have block : Not (representedIn (2*p) (outside X D) Top.top x) := by
    intro lift
    refine Exists.elim ((refine_iff_image X p A D deep u).mpr lift.choose_spec)
      fun i hi => Exists.elim hi fun d h => no (Exists.intro d ?_)
    exact (patchPush_refine X p le_sup_left d).symm.trans (congrArg (patchPush X p A) h)
  refine Exists.elim (detect_inside X p D deep x block) fun y hy =>
    Exists.elim hy.2 fun h hit => ?_
  have pay := (price_component X p x y h hit).2
  exact Exists.intro y (And.intro hy.1 (Exists.intro h (And.intro hit
    (And.intro pay (scalarRepair.saving X p x pay)))))

include hp in
/-- A stabilized unit forbids simultaneous separation for any finite
family of regular sections on any collar carrying the transition. -/
theorem stable_collision (hz : Order.coheight z = k) (stable : stableBelow X p k A)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (U V : Opens (TopCat.of (ComplexPoint X))) (reach : outside X A <= Max.max V U)
    (quiet : transitionOnly p U V (onUnion X p U V v))
    (t : ContinuousMap V Complex) (w : ContinuousMap V Real)
    (move : ContinuousMap (Prod V Complex) V) (r : Real) (collar : diskCollar U V t w move r)
    (mark : forall y : V, w y = 0 ->
      Membership.mem (pointClosed X z : Set X.left) (Point.underlying (X := X) y.val))
    (O : X.left.Opens) (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    {n : Nat} (s : Fin n -> LocalSection X O) :
    Membership.mem (closure (convexHull Real (phaseSamples X O V t w r s))) 0 := by
  by_contra sep
  have data : circleSystem X p A z v := by
    refine Exists.intro U (Exists.intro V (And.intro reach (And.intro quiet ?_)))
    refine Exists.intro t (Exists.intro w (Exists.intro move (Exists.intro r
      (And.intro collar (And.intro mark ?_)))))
    exact Exists.intro O (And.intro inside (Exists.intro n (Exists.intro s sep)))
  refine Exists.elim (circle_drop X p hp k A z v hz data u unit) fun D hd => ?_
  exact (drop_iff_unstable X p k A).mp
    (Exists.intro D (And.intro hd.2.1 hd.2.2.2.1)) stable

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
/-- The remaining input is required only on stabilized opens, on one
smooth stratum, including the generic one. -/
theorem hodge_of_circles (supply :
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (v : AmbientClass Y (2*q)) (s t : FilteredSource Y q),
        filteredToDeRhamCohomology Y q (2*q : Nat) s =
          fieldToDeRhamCohomologyLinear Rat Y (2*q) v ->
        filteredToDeRhamCohomology Y q (2*q : Nat) t =
          deRhamConj Y (2*q : Nat) (fieldToDeRhamCohomologyLinear Rat Y (2*q) v) ->
        forall k, k < q -> forall A z, cleanComponent Y q k v A z ->
        forall c, stratumReading Y q v A z c -> forall u : PatchCycles Y q A,
          relativeCohomologyEquivDualHomology Rat (stratumPair Y A z) (2*q) c
            ((relativeHomologyProjection Rat (stratumPair Y A z) (2*q)).hom u) = 1 ->
          stableBelow Y q k A -> circleSystem Y q A z v) :
    HodgeConjecture := by
  apply hodge_iff_deeper_drop.mpr
  intro Y _ _ _ q a s t hs ht r lt B y clean c read u hit
  have pos : 0 < q := lt_of_le_of_lt (Nat.zero_le r) lt
  by_cases stable : stableBelow Y q r B
  next =>
    have data := supply Y q a s t hs ht r lt B y clean c read u hit stable
    refine Exists.elim data fun U hu => Exists.elim hu fun V hv =>
      Exists.elim hv.2.2 fun g hg => Exists.elim hg fun w hw =>
      Exists.elim hw fun move hm => Exists.elim hm fun b hb =>
      Exists.elim hb.2.2 fun O hO => Exists.elim hO.2 fun n hn =>
      Exists.elim hn fun f sep => ?_
    exact False.elim (sep (stable_collision Y q pos r B y a clean.2.1 stable u
      ((read u).symm.trans hit) U V hv.1 hv.2.1 g w move b hb.1 hb.2.1 O hO.1 f))
  next => exact (drop_iff_unstable Y q r B).mpr stable

end
end LegendreTensor.Hodge
