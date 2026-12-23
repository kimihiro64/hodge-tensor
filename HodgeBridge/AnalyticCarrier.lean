/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PrimitiveBand

/-!
# Analytic compatibility on the annuli and algebraic support
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (p : Nat) (hp : 0 < p)

variable [IsProjective X.hom] (e : ReducedInput X p)
    (U : Opens (TopCat.of (ComplexPoint X))) (A : Closeds X.left) (z : X.left)

/-- In a neighborhood of every point choose a deletion inside the
stratum, match the two lower-form representatives on the remaining
intersection, and rule out a nonsplit rational class there which
maps to zero in lower forms. -/
def analyticCover : Prop :=
  forall y : ComplexPoint X, Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
    Membership.mem V y /\
    Exists fun a => isPrimitive X p hp U e a /\
    Exists fun b => isPrimitive X p hp V e b /\
    Exists fun D : Closeds X.left => Not (Membership.mem (D : Set X.left) z) /\
      let J := Min.min V (outside X (Max.max A D))
      (Exists fun r => matchedLower X p hp U V a b (J := J) inf_le_left r) /\
        forall l, Not (oddRemainder X p hp U J l)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5400 in
/-- The same deeper support kills the period on its complement
modulo A and removes the specified unit from the outside image. -/
theorem support_from_analytic (maximal : maximalQuiet X p (reducedBetti X p hp e) A z U)
    (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A)
    (unit : rationalPeriod X p (reducedBetti X p hp e) (patchPush X p A u) = 1)
    (cover : analyticCover X p hp e U A z) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p (reducedBetti X p hp e) (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  apply carrier_drop X p (reducedBetti X p hp e) A z U k hz maximal u unit
  intro y full
  refine Exists.elim (cover y) fun V hv => Exists.elim hv.2 fun a ha =>
    Exists.elim ha.2 fun b hb => Exists.elim hb.2 fun D hd =>
    Exists.elim hd.2.1 fun r hr =>
    Exists.elim (compare_primitives X p hp U V e a b ha.1 hb.1) fun q hq => ?_
  let J := Min.min V (outside X (Max.max A D))
  have h : J <= V := inf_le_left
  have split : splitsOver X p hp U V q h := by
    by_contra no
    exact hd.2.2 _ (remainder_of_match X p hp U V e a b q hq h no r hr)
  have quiet := split_quiet X p hp U V e a b q hq h split
  have le : J <= outside X A := inf_le_right.trans (outside_le X le_sup_left)
  have sub := maximal.2.2.2 (Max.max J U) le_sup_right (sup_le le maximal.2.1) quiet
  refine Exists.elim (full V hv.1 D hd.1) fun w hw => hw.2.1.2 (sub (Or.inl ?_))
  exact And.intro hw.1 (And.intro trivial (fun m => Or.elim m hw.2.1.1.2 hw.2.2))

variable (x : ComplexPoint X) (c : PeriodDomain X p)
    (v : hodgeClasses Rat X p) (s t : FilteredSource X p)

/-- The transition is fixed before the annuli. The correction
is free to depend on each individual band. -/
def bandTransition (V : Opens (TopCat.of (ComplexPoint X)))
    (a : LowerInput X p hp U) (b : LowerInput X p hp V)
    (q : OverlapInput X p hp U V) : Prop :=
  comparesPrimitives X p hp U V e a b q /\
    forall O f, punctureAt X z x O f ->
    forall N : Opens (TopCat.of (ComplexPoint X)), Membership.mem N x ->
    forall E : Closeds X.left, Not (Membership.mem (E : Set X.left) z) ->
    forall R : Real, 0 < R ->
      Exists fun P => bandFamily X p U A x c O f (bandChart X (Min.min N V) O) E R P /\
        bandObstruction X p s t U c P /\
        forall i, Exists fun h : P i <= V => Not (splitsOver X p hp U V q h) /\
          forall r, matchedLower X p hp U V a b h r ->
            oddRemainder X p hp U (P i) (oddCorrection X p hp U V q h r)

def analyticFailure : Prop :=
  (Exists fun a => isPrimitive X p hp U e a) /\
    forall V : Opens (TopCat.of (ComplexPoint X)), Membership.mem V x ->
      forall [_ctr : ContractibleSpace V], (Exists fun b => isPrimitive X p hp V e b) /\
      forall a b, isPrimitive X p hp U e a -> isPrimitive X p hp V e b ->
        (Exists fun q => comparesPrimitives X p hp U V e a b q) /\
          forall q, comparesPrimitives X p hp U V e a b q ->
            bandTransition X p hp e U A z x c s t V a b q

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5700 in
theorem analytic_of_bands (image : reducedBetti X p hp e = v.val)
    (quiet : quietOn X p v.val U) (recur : recurringBands X p v s t U A z x c) :
    analyticFailure X p hp e U A z x c s t := by
  have one : rationalPeriod X p (reducedBetti X p hp e) c = 1 := by
    rw [image]
    exact recur.2.1
  refine And.intro ((quiet_iff_primitive X p hp U e).mp ?_) ?_
  next => rw [image]; exact quiet
  intro V hx ctr
  refine And.intro (chart_primitive X p hp V e) ?_
  intro a b ha hb
  refine And.intro (compare_primitives X p hp U V e a b ha hb) ?_
  intro q hq
  refine And.intro hq ?_
  intro O f good N hn E miss R hr
  refine Exists.elim (recur.2.2.2 O f good (Min.min N V) (And.intro hn hx) E miss R hr)
    fun P hP => Exists.intro P (And.intro hP.1 (And.intro hP.2 ?_))
  intro i
  have le : P i <= V := ((hP.1.1 i).trans inf_le_left).trans (inf_le_left.trans inf_le_right)
  have no := charged_nonsplit X p hp U V e a b q hq le c one (hP.1.2.1 i)
  exact Exists.intro le (And.intro no (remainder_of_match X p hp U V e a b q hq le no))

/-- A failure at the same stratum for every reduced representative
of this rational class. -/
def analyticStratum (k : Nat) : Prop :=
  failedBands X p v s t A z k /\
    (Exists fun d => reducedBetti X p hp d = v.val) /\
    forall W, thinCarrier X p v.val A z W ->
      Exists fun y => fullGerm X A z W y /\
      Exists fun u => recurringBands X p v s t W A z y u /\
      forall d, reducedBetti X p hp d = v.val ->
        Not (analyticCover X p hp d W A z) /\ analyticFailure X p hp d W A z y u s t

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
theorem analytic_stratum_of_failure (k : Nat) (fail : failedBands X p v s t A z k) :
    analyticStratum X p hp A z v s t k := by
  refine And.intro fail (And.intro ((reduced_image X p hp _).mpr v.property) ?_)
  intro W thin
  refine Exists.elim (fail.2.2.2 W thin).2 fun y hy => Exists.elim hy.2 fun u hu =>
    Exists.intro y (And.intro hy.1 (Exists.intro u (And.intro hu ?_)))
  intro d hd
  refine And.intro ?_ (analytic_of_bands X p hp d W A z y u v s t hd thin.1.2.2.1 hu)
  intro cover
  refine Exists.elim (LinearMap.mem_range.mp hu.1) fun b hb => ?_
  have unit : rationalPeriod X p (reducedBetti X p hp d) (patchPush X p A b) = 1 := by
    rw [hd]
    exact (congrArg (rationalPeriod X p v.val) hb).trans hu.2.1
  have maximal : maximalQuiet X p (reducedBetti X p hp d) A z W := by
    rw [hd]
    exact thin.1
  refine Exists.elim (support_from_analytic X p hp d W A z maximal k fail.2.1.2.1 b unit cover)
    fun D hD => ?_
  exact (drop_iff_unstable X p k A).mp
    (Exists.intro D (And.intro hD.2.1 hD.2.2.2.1)) fail.1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_analytic_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          analyticStratum Y q pos D y w a b k := by
  refine Exists.elim (hodge_annular_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (analytic_stratum_of_failure Y q pos D y w a b k hy)))))))))))))))

end
end LegendreTensor.Hodge
