/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LevelBoundary

/-!
# A sharp obstruction on one compact carrier for a finite family of levels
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
    (A : Closeds X.left) (z : X.left) (b : PeriodDomain X p)
    (U V : PatchOpen X) (k : Nat) (e : ReducedInput X p)

set_option maxHeartbeats 1400000 in
/-- Only cut the part of the chosen level on the current stratum.
Every point of the level away from that stratum is already covered
by the old open. This need not hold for the new chart alone. -/
theorem puncture_chart (lt : k < p) (hz : Order.coheight z = k)
    (base : away X A z <= U)
    (D E Z : Closeds X.left) (he : stratumCut X z E) (deep : codimAtLeast X p Z) :
    let F := Max.max E (Min.min Z (pointClosed X z))
    let B := cutOpen X A U D
    let C := cutOpen X A V D
    stratumCut X z F /\ codimAtLeast X (k+1) F /\
      cutOpen X A (Max.max B C) F <= Max.max B (offLevel X C Z) := by
  intro F B C
  have proper : stratumCut X z (Min.min Z (pointClosed X z)) := by
    refine And.intro inf_le_right ?_
    intro mem
    exact (not_le_of_gt lt) (ENat.natCast_le_natCast.mp ((deep z mem.1).trans hz.le))
  have cut := cut_join X z he proper
  refine And.intro cut (And.intro (proper_depth X z F cut.1 cut.2 k hz) ?_)
  intro y hy
  refine Or.elim hy.1 Or.inl fun yc => ?_
  by_cases level : Membership.mem (Z : Set X.left) (Point.underlying (X := X) y)
  next =>
    have old : Membership.mem (away X A z) y := by
      refine And.intro trivial ?_
      intro m
      exact Or.elim m (fun a => hy.2.2 (Or.inl a))
        (fun u => hy.2.2 (Or.inr (Or.inr (And.intro level u))))
    exact Or.inl (And.intro (base old) yc.2)
  next => exact Or.inr (And.intro yc (And.intro trivial level))

/-- Choose the coordinates and infinite sets of possible shifts first.
A single algebraic level family and a single proper cut work for every
decomposition of the analytic transition. The compact carrier may depend
on the decomposition. The detecting maps can be chosen after it. -/
def levelChart : Prop :=
  geometricChart X p hp v s A z b U V k e /\
  Exists fun a => Exists fun q => comparesPrimitives X p hp U V e a 0 q /\
    forall D, stratumCut X z D ->
      let B := cutOpen X A U D
      let C := cutOpen X A V D
      let S := Max.max B C
      let h := comparedCut X p hp U V A D q
      let u := signedOnCut X p hp U V A D a
      lowMap X p B C h = u /\
      forall (I : Type) [Fintype I] (centers : I -> Fin p -> Set Complex)
        (tup : I -> ContinuousMap C (Fin p -> Complex)),
        (forall i j, (centers i j).Infinite) ->
        (forall i j, closedLevels X C (fun y => tup i y j)) ->
        Exists fun Z => sharedLevels X p C centers tup Z /\
        Exists fun F => stratumCut X z F /\ codimAtLeast X (k+1) F /\
          cutImage X p A S F = allCuts X p A z S /\
          cutOpen X A S F <= Max.max B (offLevel X C Z) /\
          forall g, lowMap X p B C g = u ->
            (Exists fun w => h = g + filteredImage X p B C w) /\
            forall w, h = g + filteredImage X p B C w ->
            forall r : OddReturn X p,
              CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _ ->
            forall L, calibrated X p A z S b L ->
              compactTerms X p hp b B C (offLevel X C Z) inf_le_left r
                g (filteredImage X p B C w) L

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5400 in
theorem levels_on_chart (lt : k < p) (hz : Order.coheight z = k)
    (chart : geometricChart X p hp v s A z b U V k e) :
    levelChart X p hp v s A z b U V k e := by
  refine Exists.elim chart.2.2 fun a ha => Exists.elim ha fun q hq =>
    And.intro chart (Exists.intro a (Exists.intro q (And.intro hq.1 ?_)))
  intro D hd B C S h u
  refine Exists.elim (hq.2 D hd) fun E he => And.intro he.2.2.2.1 ?_
  intro I inst centers tup large levels
  refine Exists.elim (select_shared_levels X p C centers tup large levels) fun Z hZ => ?_
  let F := Max.max E (Min.min Z (pointClosed X z))
  have cut := puncture_chart X p A z U V k lt hz chart.1.1.1 D E Z he.1 hZ.1
  have stable : cutImage X p A S F = allCuts X p A z S :=
    le_antisymm ((cutImage_mono X p A (le_refl S) (le_sup_left : E <= F)).trans
      he.2.2.1.le) (allCuts_le X p A z S cut.1)
  refine Exists.intro Z (And.intro hZ (Exists.intro F (And.intro cut.1
    (And.intro cut.2.1 (And.intro stable (And.intro cut.2.2 ?_))))))
  intro g hg
  have lift := he.2.2.2.2 g hg
  refine And.intro lift.1 ?_
  intro w hw r ret L cal
  exact compact_terms X p hp A z b B C (offLevel X C Z) inf_le_left r
    g (filteredImage X p B C w) L F cut.2.2 cal (lift.2 w hw r ret F cut.1 le_sup_left)

def levelStratum : Prop :=
  geometricStratum X p hp v s t A z k /\
  Exists fun e => reducedBetti X p hp e = v.val /\
    Exists fun y => Exists fun c => mobileUnit X p v.val A z y c /\
      stratumPrices X p v c /\ (Exists fun d => survives X p k v A z d c) /\
      Exists fun N : PatchOpen X => Membership.mem N y /\ isPrimitive X p hp N e 0 /\
        Exists fun W => levelChart X p hp v s A z c W N k e

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
theorem levels_at_failure (lt : k < p) (stall : geometricStratum X p hp v s t A z k) :
    levelStratum X p hp v s t A z k := by
  have germ := stall.1.1.1.1
  have hz := germ.1.1.1.2.1.2.1
  refine Exists.elim stall.2 fun d hd => Exists.elim hd.2 fun y hy =>
    Exists.elim hy fun c hc => Exists.elim hc.2.2.2 fun N hn =>
    Exists.elim hn.2.2 fun W hw => ?_
  exact And.intro stall (Exists.intro d (And.intro hd.1 (Exists.intro y
    (Exists.intro c (And.intro hc.1 (And.intro hc.2.1 (And.intro hc.2.2.1
      (Exists.intro N (And.intro hn.1 (And.intro hn.2.1
        (Exists.intro W (levels_on_chart X p hp v s A z c W N k d lt hz hw))))))))))))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_level_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          levelStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_geometric_reading_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (levels_at_failure Y q pos w a b D y k hk.1 hy)))))))))))))))

end
end LegendreTensor.Hodge
