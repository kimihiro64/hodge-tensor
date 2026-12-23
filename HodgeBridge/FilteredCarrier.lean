/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredAnnulus

/-!
# Algebraic support from corrections on whole regular annuli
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
    (U : Opens (TopCat.of (ComplexPoint X))) (A : Closeds X.left) (z : X.left)
    (x : ComplexPoint X) (c : PeriodDomain X p)

set_option maxHeartbeats 1600000 in
/-- The observer in the rank test itself persists on each generic patch. -/
theorem recurringBands.joint (recur : recurringBands X p v s t U A z x c) :
    jointLift X p A z U x c := by
  intro W gen
  refine Exists.elim gen fun N hn => Exists.elim hn.2 fun E he =>
    Exists.elim recur.2.2.1 fun O ho => Exists.elim ho fun f hf =>
    Exists.elim (recur.2.2.2 O f hf N hn.1 E he.1 1 zero_lt_one) fun P hP => ?_
  have sub : P 0 <= Min.min W (outside X A) := by
    intro y hy
    have h := hP.1.1 0 hy
    exact And.intro (he.2 (And.intro h.1.1 (And.intro trivial (fun m => h.2.2 (Or.inr m)))))
      (And.intro trivial (fun m => h.2.2 (Or.inl m)))
  let le := sup_le_sup sub (le_refl U)
  refine Exists.elim (hP.1.2.1 0) fun a ha =>
    Exists.intro (openHomologyMap (2*p) le a) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) le le_top) a).symm.trans ha

/-- The corrections can depend on the inner radius. Only the
actual filtered fiber over one complex correction is tested. -/
def annularCover : Prop :=
  forall y : ComplexPoint X, (Exists fun O => Exists fun f => punctureAt X z y O f) ->
    Exists fun O => Exists fun f => punctureAt X z y O f /\
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) => Membership.mem V y /\
    Exists fun R : Real => 0 < R /\
      forall d : Real, 0 < d -> d <= R ->
      Exists fun l : Real => 0 < l /\ l < d /\
        let W := fullAnnulus X V A y O f l R
        Exists fun e => reducedBetti X p hp e = v.val /\
        Exists fun a => isPrimitive X p hp U e a /\
        Exists fun b => isPrimitive X p hp V e b /\
        Exists fun q => comparesPrimitives X p hp U V e a b q /\
        let u := restrictOdd X p hp U V q (J := W) inf_le_left
        Exists fun r => complexMatch X p hp U W u r /\
          forall w, filteredImage X p U W w = correctedImage X p hp U W u r ->
            Not (persistentFiltered X p U W w)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5800 in
/-- The local input requires no choice of global algebraic support
and no exclusion of unrelated rational classes on the overlap. -/
theorem support_from_filtered (maximal : maximalQuiet X p v.val A z U)
    (below : Order.coheight z < dim X.left) (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v.val (patchPush X p A u) = 1)
    (cover : annularCover X p hp v U A z) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v.val (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  apply carrier_drop X p v.val A z U k hz maximal u unit
  intro y full
  have puncture := puncture_of_full X p v U A z y maximal full below
  refine Exists.elim (observer_after_deletions X p v.val A z U maximal y full) fun c hc =>
    Exists.elim (cover y puncture) fun O ho => Exists.elim ho fun f hf =>
    Exists.elim hf.2 fun V hv => Exists.elim hv.2 fun R hr =>
    Exists.elim (filtered_threshold X p hp U V A z y c O f hc.2.2 hf.1 hv.1 R hr.1) fun d hd =>
    Exists.elim (hr.2 d hd.1 hd.2.1) fun l hl =>
    Exists.elim hl.2.2 fun e he => Exists.elim he.2 fun a ha =>
    Exists.elim ha.2 fun b hb => Exists.elim hb.2 fun q hq =>
    Exists.elim hq.2 fun r h => ?_
  have one : rationalPeriod X p (reducedBetti X p hp e) c = 1 := by
    rw [he.1]
    exact hc.2.1
  have fail := (hd.2.2 l hl.1 hl.2.1).2 e one a b q hq.1
  have bad := fail.1 r h.1
  exact Exists.elim bad.1 fun w hw => h.2 w hw (bad.2 w hw)

def filteredStratum (k : Nat) : Prop :=
  analyticStratum X p hp A z v s t k /\
  forall W, thinCarrier X p v.val A z W ->
    Not (annularCover X p hp v W A z) /\
    Exists fun y => fullGerm X A z W y /\
    Exists fun b => recurringBands X p v s t W A z y b /\
    (forall e, reducedBetti X p hp e = v.val ->
      analyticFailure X p hp e W A z y b s t) /\
    forall V : Opens (TopCat.of (ComplexPoint X)), Membership.mem V y ->
    forall O f, punctureAt X z y O f ->
    forall R : Real, 0 < R ->
      Exists fun d : Real => 0 < d /\ d <= R /\
      forall l : Real, 0 < l -> l < d ->
        let J := fullAnnulus X V A y O f l R
        carriesUnit X p W b J /\
        forall e, rationalPeriod X p (reducedBetti X p hp e) b = 1 ->
        forall a c q, comparesPrimitives X p hp W V e a c q ->
          filteredTest X p hp W V a c q (J := J) inf_le_left

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5600 in
theorem filtered_stratum (below : p < dim X.left) (k : Nat) (small : k < p)
    (stall : analyticStratum X p hp A z v s t k) :
    filteredStratum X p hp v s t A z k := by
  refine And.intro stall ?_
  intro W thin
  refine Exists.elim (stall.2.2 W thin) fun y hy => Exists.elim hy.2 fun b hb =>
    And.intro ?_ (Exists.intro y (And.intro hy.1 (Exists.intro b
      (And.intro hb.1 (And.intro (fun e he => (hb.2 e he).2) ?_)))))
  next =>
    intro cover
    refine Exists.elim (LinearMap.mem_range.mp hb.1.1) fun u hu => ?_
    have one : rationalPeriod X p v.val (patchPush X p A u) = 1 :=
      (congrArg (rationalPeriod X p v.val) hu).trans hb.1.2.1
    have hz := stall.1.2.1.2.1
    have lt : Order.coheight z < dim X.left := by
      rw [hz]
      exact ENat.natCast_lt_natCast.mpr (small.trans below)
    refine Exists.elim (support_from_filtered X p hp v W A z thin.1 lt k hz u one cover)
      fun D hD => ?_
    exact (drop_iff_unstable X p k A).mp
      (Exists.intro D (And.intro hD.2.1 hD.2.2.2.1)) stall.1.1
  next =>
    intro V hv O f reg R hr
    exact filtered_threshold X p hp W V A z y b O f
      (recurringBands.joint X p v s t W A z y b hb.1) reg hv R hr

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_filtered_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          filteredStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_analytic_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (filtered_stratum Y q pos w a b D y h.1 k hk.1 hy)))))))))))))))

end
end LegendreTensor.Hodge
