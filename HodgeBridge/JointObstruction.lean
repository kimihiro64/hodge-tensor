/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TransitionCut

/-!
# A failure forces simultaneous invisible links at all scales
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : hodgeClasses Rat X p) (k : Nat) (A : Closeds X.left) (z : X.left)

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (x : ComplexPoint X)

/-- The transition on every sufficiently small chart comes from
a cohomology class. The finite family can be chosen after seeing
the chart, the class and the normalized observer. -/
def linkTests (b : PeriodDomain X p) : Prop :=
  (forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x /\ ContractibleSpace W /\ W <= N /\
        Exists fun a => readsTransition X p v.val hp U W a) /\
  forall W : Opens (TopCat.of (ComplexPoint X)), Membership.mem W x ->
    (forall (n : Nat) (q : ContinuousMap W (ProbeSpace n)) (K : Set (ProbeSpace n))
      (miss : forall y, Not (Membership.mem K (overlapTuple X n W q U y))),
      K.Finite -> fromSections X W n q ->
        blindAfter X p z U W x (sectionLink X p U W q K miss)) /\
    forall a, readsTransition X p v.val hp U W a ->
      Not (linkRepair X p z U W x a) /\
      forall (I : Type) [Fintype I] (M : I -> Type)
        (F : forall i, OpenGroup (2*p-1) (Min.min W U) -> M i),
        (forall i, blindAfter X p z U W x (F i)) ->
        let T := linkDual X p (Min.min W U) a
        Exists fun w : OpenGroup (2*p-1) (Min.min W U) =>
          linkLift X p hp U W b w /\ T w = 1 /\ T (-w) = -1 /\
          (forall r : Rat, forall i, F i (HSMul.hSMul r w) = F i 0) /\
          forall decode : (forall i, M i) -> Complex,
            1 <= Norm.norm (decode (fun i => F i w) - (T w : Complex)) \/
            1 <= Norm.norm (decode (fun i => F i (-w)) - (T (-w) : Complex))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem link_tests_at (thin : thinCarrier X p v.val A z U) (full : fullGerm X A z U x)
    (b : PeriodDomain X p) (unit : rationalPeriod X p v.val b = 1)
    (joint : jointLift X p A z U x b) : linkTests X p v z hp U x b := by
  constructor
  next =>
    intro N hn
    refine Exists.elim (exists_contractibleOpen_le X x N hn) fun W hw => ?_
    have ct : ContractibleSpace W := hw.2.1
    exact Exists.intro W (And.intro hw.1 (And.intro ct (And.intro hw.2.2
      (transition_class X p v.val hp U W thin.1.2.2.1))))
  next =>
    intro W hx
    refine And.intro ?_ ?_
    next =>
      intro n q K miss fin reg
      exact section_link_blind X p v.val A z U W x thin full hx q K miss fin reg
    next =>
      intro a read
      refine And.intro (full_no_repair X p v.val A z hp U W x thin.1 full hx a read) ?_
      intro I iM M F blind
      exact link_collision X p v.val A z hp U W x hx F blind b unit joint
        (linkDual X p (Min.min W U) a) read

/-- A successful local decomposition may vary with the point.
It cannot exist throughout a carrier of a stalled unit. -/
def coversByTransitions : Prop :=
  forall y : ComplexPoint X,
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) => Membership.mem W y /\
      Exists fun a : linkClass X p (Min.min W U) =>
        readsTransition X p v.val hp U W a /\ linkRepair X p z U W y a

def forcedLinks : Prop :=
  cleanComponent X p k v.val A z /\
    (Exists fun W => thinCarrier X p v.val A z W) /\
    forall W, thinCarrier X p v.val A z W ->
      Not (coversByTransitions X p v z hp W) /\
      Exists fun y => fullGerm X A z W y /\ carrierPrices X A z W y /\
        Exists fun b => localizedObserver X p v k A z W y b /\
          jointLift X p A z W y b /\ linkTests X p v z hp W y b

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
theorem links_of_failed_class (below : p < dim X.left)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val)) :
    Exists fun r => r < p /\ Exists fun D => Exists fun y =>
      forcedLinks X p v r D y hp := by
  refine Exists.elim (stalled_stratum X p hp v bad) fun r hr =>
    Exists.elim hr.2 fun D hd => Exists.elim hd.2 fun y hy =>
    Exists.elim hy.2 fun a ha => Exists.elim (LinearMap.mem_range.mp ha.1) fun u hu => ?_
  have stable : stableBelow X p r D := by
    by_contra no
    exact hd.1 ((drop_iff_unstable X p r D).mpr no)
  have one : rationalPeriod X p v.val (patchPush X p D u) = 1 :=
    (congrArg (rationalPeriod X p v.val) hu).trans ha.2.1
  refine Exists.intro r (And.intro hr.1 (Exists.intro D (Exists.intro y
    (And.intro hy.1 (And.intro (thin_carrier X p v.val D y r hr.1 hy.1) ?_)))))
  intro W thin
  refine And.intro ?_ ?_
  next =>
    intro data
    refine Exists.elim (support_from_local_transitions X p v.val D y hp W thin.1 r
      hy.1.2.1 u one data) fun C hc =>
      hd.1 (Exists.intro C (And.intro hc.2.1 hc.2.2.2.1))
  next =>
    refine Exists.elim (obstruction_at_point X p v r D y W hr.1 below hy.1 stable u one thin.1)
      fun t ht => Exists.elim (observer_after_deletions X p v.val D y W thin.1 t ht.1)
      fun b hb => ?_
    have lift := lifts_of_stableBelow X p r hr.1 stable b hb.1
    have near : localizedObserver X p v r D y W t b :=
      And.intro hb.2.1 (And.intro
        (fun N hn => hb.2.2 N (genericPatch.neighborhood X y t hn))
        (And.intro (price_stratum X p hp v b lift hb.2.1)
          (stable_reading X p r v stable hy.1 b hb.1 hb.2.1)))
    exact Exists.intro t (And.intro ht.1 (And.intro ht.2.1 (Exists.intro b
      (And.intro near (And.intro hb.2.2
        (link_tests_at X p v D y hp W t thin ht.1 b hb.2.1 hb.2.2))))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
/-- The only assumption is failure of the pinned conjecture.
The link tests and all arithmetic prices use a single observer. -/
theorem hodge_failure_on_links (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
        Exists fun r => r < q /\ Exists fun D => Exists fun y =>
          forcedLinks Y q w r D y pos := by
  by_contra no
  apply bad
  apply hodge_iff_interior.mpr
  intro Y i sm pr q pos below e b unit
  apply (patchSaving_iff Y q b).mpr
  intro lift
  let w : hodgeClasses Rat Y q := Subtype.mk (reducedBetti Y q pos e)
    ((reduced_image Y q pos _).mp (Exists.intro e rfl))
  have fail : Not (Membership.mem (algebraicCycleClassSpan Y q) w.val) := by
    intro alg
    exact one_ne_zero (unit.symm.trans ((algebraic_iff_lift_tests Y q w.val).mp alg b lift))
  refine Exists.elim w.property.1 fun s hs => Exists.elim w.property.2 fun t ht => ?_
  apply no
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro below (Exists.intro w
      (Exists.intro s (Exists.intro t (And.intro (And.intro hs ht)
        (links_of_failed_class Y q w pos below fail)))))))))))

end
end LegendreTensor.Hodge
