/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CutTransition

/-!
# One surviving observer and a filtered class after arbitrary proper cuts
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (v : hodgeClasses Rat X p) (s t : FilteredSource X p)
    (U V : PatchOpen X) (A : Closeds X.left) (z : X.left)
    (x : ComplexPoint X) (b : PeriodDomain X p)

/-- An analytic test on the restrictions of s after a deletion
from the old open as well as from the chart. -/
def clearsCut (D : Closeds X.left) : Prop :=
  let B := cutOpen X A U D
  let C := cutOpen X A V D
  clearsSides X p B C (onFiltered X p (Max.max B C) s)

/-- The lift and its side correction are chosen once. Even the
rational return may be chosen anew after the larger deletion. -/
def lastingLift (q : OverlapInput X p hp U V) (D : Closeds X.left) : Prop :=
  let B := cutOpen X A U D
  let C := cutOpen X A V D
  (Exists fun l => complexMatch X p hp B C (cutOdd X p hp U V q A D) l) /\
  forall l, complexMatch X p hp B C (cutOdd X p hp U V q A D) l ->
    (Exists fun w => filteredImage X p B C w =
      correctedImage X p hp B C (cutOdd X p hp U V q A D) l) /\
    forall w, filteredImage X p B C w =
      correctedImage X p hp B C (cutOdd X p hp U V q A D) l ->
      forall E, stratumCut X z E -> forall le : D <= E,
        persistentFiltered X p (cutOpen X A U E) (cutOpen X A V E)
          (pullCutLift X p U V A D w E le)

/-- First choose the chart, then the maximal quiet open. Neither
depends on a representative, lower primitive, transition or cut. -/
def chargedChart : Prop :=
  maximalQuiet X p v.val A z U /\
  (forall D, stratumCut X z D -> carriesUnit X p (cutOpen X A U D) b (cutOpen X A V D)) /\
  forall e, reducedBetti X p hp e = v.val -> isPrimitive X p hp V e 0 ->
    (Exists fun a => isPrimitive X p hp U e a) /\
    forall a, isPrimitive X p hp U e a ->
      (Exists fun q => comparesPrimitives X p hp U V e a 0 q) /\
      forall q, comparesPrimitives X p hp U V e a 0 q ->
        forall D, stratumCut X z D ->
          Not (fromSides X (cutOpen X A U D) (cutOpen X A V D) (cutOdd X p hp U V q A D)) /\
          (clearsCut X p s U V A D -> lastingLift X p hp U V A z q D)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
theorem charge_chart (pair : filteredPair X p v s t)
    (unit : mobileUnit X p v.val A z x b) (hx : Membership.mem V x) :
    Exists fun W => chargedChart X p hp v s W V A z b := by
  refine Exists.elim (mobileUnit.maximal X p v.val A z V x b unit hx) fun W hw =>
    Exists.intro W (And.intro hw.1 (And.intro hw.2 ?_))
  intro e he hv
  have one : rationalPeriod X p (reducedBetti X p hp e) b = 1 := by
    rw [he]
    exact unit.1
  have eq := pair.1
  rw [<- he] at eq
  refine And.intro ((quiet_iff_primitive X p hp W e).mp ?_) ?_
  next => rw [he]; exact hw.1.2.2.1
  intro a ha
  refine And.intro (compare_primitives X p hp W V e a 0 ha hv) ?_
  intro q hq D hd
  have no (E) (h : stratumCut X z E) :=
    cut_nonsplit X p hp W V e a q A E hq b one (hw.2 E h)
  refine And.intro (no D hd) ?_
  intro clears
  refine And.intro ((cut_test X p hp W V e a q A D ha hv hq s eq).mpr clears) ?_
  intro l hl
  refine And.intro (lift_complex_match X p hp (cutOpen X A W D) (cutOpen X A V D)
    (cutOdd X p hp W V q A D) l hl) ?_
  intro w hw' E h le
  exact persist_after_cut X p hp W V q A D l w hw' E le (no E h)

def cutStratum (k : Nat) : Prop :=
  locusStratum X p hp v s t A z k /\
  Exists fun y => Exists fun c => mobileUnit X p v.val A z y c /\
    stratumPrices X p v c /\ (Exists fun d => survives X p k v A z d c) /\
    (forall e, reducedBetti X p hp e = v.val ->
      Exists fun N : PatchOpen X => Membership.mem N y /\ isPrimitive X p hp N e 0) /\
    forall N : PatchOpen X, Membership.mem N y ->
      Exists fun W => chargedChart X p hp v s W N A z c

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem cut_at_failure (pair : filteredPair X p v s t) (k : Nat) (lt : k < p)
    (stall : locusStratum X p hp v s t A z k) :
    cutStratum X p hp v s t A z k := by
  have failed := stall.1.1.1.1
  have clean := failed.2.1
  have unit : Exists fun y => Exists fun c => mobileUnit X p v.val A z y c := by
    by_contra! no
    refine Exists.elim failed.2.2.1 fun W hw =>
      Exists.elim (failed.2.2.2 W hw).2 fun y hy =>
      Exists.elim hy.2 fun c hc => Exists.elim (LinearMap.mem_range.mp hc.1) fun u hu => ?_
    have one : rationalPeriod X p v.val (patchPush X p A u) = 1 :=
      (congrArg (rationalPeriod X p v.val) hu).trans hc.2.1
    refine Exists.elim (support_of_no_mobile X p v.val A z clean.2.2.2.2 k clean.2.1 u one no)
      fun D hd => ?_
    exact (drop_iff_unstable X p k A).mp
      (Exists.intro D (And.intro hd.2.1 hd.2.2.2.1)) failed.1
  refine Exists.elim unit fun y hy => Exists.elim hy fun c hc => ?_
  have mem := mobileUnit.mem_outsideImage X p v.val A z y c hc
  have lift := lifts_of_stableBelow X p k lt failed.1 c mem
  refine And.intro stall (Exists.intro y (Exists.intro c (And.intro hc
    (And.intro (price_stratum X p hp v c lift hc.1)
      (And.intro (stable_reading X p k v failed.1 clean c mem hc.1) (And.intro ?_
        (fun N h => charge_chart X p hp v s t N A z y c pair hc h)))))))
  intro e _
  refine Exists.elim (zero_primitive_near X Top.top y p hp e trivial)
    fun N hn => Exists.intro N (And.intro hn.1 hn.2.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_cut_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          cutStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_locus_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (cut_at_failure Y q pos w a b D y hb.1 k hk.1 hy)))))))))))))))

end
end LegendreTensor.Hodge
