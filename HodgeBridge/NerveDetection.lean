/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import NerveTransition

/-!
# A finite dyadic nerve for every analytic transition at the stalled stratum
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (v : hodgeClasses Rat X p) (s t : FilteredSource X p)
    (A : Closeds X.left) (z : X.left) (b : PeriodDomain X p) (x : ComplexPoint X)
    (U V : PatchOpen X) (k : Nat) (e : ReducedInput X p)

/-- The mesh and weights may depend on the compact carrier. The
same decoder sees both readings on that carrier for all choices
of subordinate continuous weights. -/
def nerveChart : Prop :=
  detectingChart X p hp v s A z b x U V k e /\
  Exists fun a => Exists fun q => comparesPrimitives X p hp U V e a 0 q /\
    forall D, stratumCut X z D ->
      let B := cutOpen X A U D
      let C := cutOpen X A V D
      let S := Max.max B C
      let h := comparedCut X p hp U V A D q
      let u := signedOnCut X p hp U V A D a
      lowMap X p B C h = u /\
      Exists fun L => calibrated X p A z S b L /\
      Exists fun r : OddReturn X p =>
        CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _ /\
        forall (I : Type) [Fintype I] (centers : I -> Fin p -> Set Complex)
          (tup : I -> ContinuousMap C (Fin p -> Complex)),
          (forall i j, (centers i j).Infinite) ->
          (forall i j, closedLevels X C (fun y => tup i y j)) ->
          Exists fun Z => sharedLevels X p C centers tup Z /\
            forall g, lowMap X p B C g = u ->
              Exists fun w => h = g + filteredImage X p B C w /\
                nerveTerms X p hp b x B C (offLevel X C Z) r
                  g (filteredImage X p B C w) L

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
theorem nerve_detection (src : (V : Set (ComplexPoint X)) <= (fullChart X x).source)
    (data : detectingChart X p hp v s A z b x U V k e) :
    nerveChart X p hp v s A z b x U V k e := by
  refine Exists.elim data.2 fun a ha => Exists.elim ha fun q hq =>
    And.intro data (Exists.intro a (Exists.intro q (And.intro hq.1 ?_)))
  intro D hd B C S h u
  have test := hq.2 D hd
  refine Exists.elim test.2 fun L hl => Exists.elim hl.2 fun r hr =>
    And.intro test.1 (Exists.intro L (And.intro hl.1 (Exists.intro r (And.intro hr.1 ?_))))
  intro I inst centers tup large levels
  refine Exists.elim (hr.2 I centers tup large levels) fun Z hZ =>
    Exists.intro Z (And.intro hZ.1 ?_)
  intro g hg
  refine Exists.elim (hZ.2 g hg) fun w hw => Exists.intro w (And.intro hw.1 ?_)
  exact encode_terms X p hp b x B C (offLevel X C Z) inf_le_left r g (filteredImage X p B C w)
    L (fun _ hy => src hy.1) hw.2

def nerveStratum : Prop :=
  levelStratum X p hp v s t A z k /\
  Exists fun e => reducedBetti X p hp e = v.val /\
    Exists fun y => Exists fun c => mobileUnit X p v.val A z y c /\
      stratumPrices X p v c /\ (Exists fun d => survives X p k v A z d c) /\
      Exists fun N : PatchOpen X => Membership.mem N y /\ isPrimitive X p hp N e 0 /\
        Exists fun W => nerveChart X p hp v s A z c y W N k e

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
theorem nerve_at_failure (lt : k < p) (stall : levelStratum X p hp v s t A z k) :
    nerveStratum X p hp v s t A z k := by
  have reading := stall.1.1
  have germ := reading.1.1.1
  have hz := germ.1.1.1.2.1.2.1
  refine Exists.elim stall.2 fun d hd => Exists.elim reading.2 fun y hy =>
    Exists.elim hy fun c hc => Exists.elim (hc.2.2.2.1 d hd.1) fun O ho => ?_
  let P : PatchOpen X := Opens.mk (fullChart X y).source (fullChart X y).open_source
  let N := Min.min O P
  have hn : Membership.mem N y := And.intro ho.1 (mem_localChart_source X (dim X.left) y)
  have pn : isPrimitive X p hp N d 0 := by
    have prim := ho.2
    have sub : N <= O := inf_le_left
    unfold isPrimitive at prim
    rw [zero_comp] at prim
    unfold isPrimitive
    rw [zero_comp, <- analyticOn_natural X p hp sub d, <- prim, comp_zero]
  refine Exists.elim (hc.2.2.2.2 N hn) fun W hw => ?_
  have chart := realize_chart X p hp v s A z c W N k hz d hd.1 pn hc.1.1 hw.1 hw.2
  have levels := levels_on_chart X p hp v s A z c W N k d lt hz chart
  have src : (N : Set (ComplexPoint X)) <= (fullChart X y).source := fun _ h => h.2
  have geom := chart_detection X p hp v s A z c y W N k d src levels
  have detector := nerve_detection X p hp v s A z c y W N k d src geom
  exact And.intro stall (Exists.intro d (And.intro hd.1 (Exists.intro y
    (Exists.intro c (And.intro hc.1 (And.intro hc.2.1 (And.intro hc.2.2.1
      (Exists.intro N (And.intro hn (And.intro pn (Exists.intro W detector)))))))))))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_nerve_detection (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          nerveStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_level_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (nerve_at_failure Y q pos w a b D y k hk.1 hy)))))))))))))))

end
end LegendreTensor.Hodge
