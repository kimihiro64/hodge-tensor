/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CutRepresentative

/-!
# Two transition contributions on a single representative after algebraic deletion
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
    (B C : PatchOpen X) (r : OddReturn X p)

def termBoundary (g : OnMeeting X B C (OddForms X p)) : EvenReading X p (Max.max B C) :=
  derivedOverlapBoundary X p B C (CategoryStruct.comp g r)

def twoTerms (g j : OnMeeting X B C (OddForms X p)) : Bool -> EvenReading X p (Max.max B C)
  | true => termBoundary X p B C r g
  | false => termBoundary X p B C r j

/-- One cycle works on both terms. The bound is on the dimension
of the change in the two readings when changing the lift of b. -/
def realizedPair (g j : OnMeeting X B C (OddForms X p)) (E : Closeds X.left) : Prop :=
  let S := Max.max B C
  let T := cutOpen X A S E
  let f := twoTerms X p B C r g j
  let H := testSpace X p S f
  adjustmentRank X p A S E H < Module.finrank Rat H /\
  Module.finrank Rat H <= 2 /\
  forall L, calibrated X p A z S b L ->
    Exists fun d : OpenGroup (2*p) T => cutPush X p A S E d = b /\
      let value (i : Bool) := integrateArrow X p T
        (CategoryStruct.comp (openIn X (cutInclusion X A S E)) (f i)) d
      value true = returnedValue X p B C L r g /\
      value false = returnedValue X p B C L r j /\
      value true + value false = 1

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5600 in
theorem realize_two (one : rationalPeriod X p v.val b = 1)
    (mem : Membership.mem (allCuts X p A z (Max.max B C)) b)
    (g j : OnMeeting X B C (OddForms X p))
    (total : termBoundary X p B C r (g+j) = rationalArrow X p (Max.max B C) v.val)
    (E : Closeds X.left) (he : stratumCut X z E) :
    realizedPair X p A z b B C r g j E := by
  let S := Max.max B C
  let f := twoTerms X p B C r g j
  let H := testSpace X p S f
  have sum : f true + f false = rationalArrow X p S v.val := by
    unfold termBoundary at total
    rw [Preadditive.add_comp, derivedOverlapBoundary_add] at total
    exact total
  have unit : Membership.mem H (integrateArrow X p S (rationalArrow X p S v.val)) := by
    rw [<- sum, map_add]
    have hit (i : Bool) : Membership.mem H (integrateArrow X p S (f i)) :=
      Submodule.subset_span (Exists.intro i rfl)
    exact H.add_mem (hit true) (hit false)
  have cost := finite_readings X p A z S b E f v.val one unit mem he
  refine And.intro cost.1 (And.intro cost.2.1 ?_)
  intro L cal
  refine Exists.elim (cost.2.2 L cal) fun d hd =>
    Exists.intro d (And.intro hd.1 (And.intro (hd.2 true) (And.intro (hd.2 false) ?_)))
  let u (i : Bool) := integrateArrow X p (cutOpen X A S E)
    (CategoryStruct.comp (openIn X (cutInclusion X A S E)) (f i)) d
  have pair : u true + u false = L (f true) + L (f false) :=
    (congrArg (fun x => x + u false) (hd.2 true)).trans
      (congrArg (fun x => L (f true) + x) (hd.2 false))
  exact pair.trans
    ((map_add L (f true) (f false)).symm.trans ((congrArg L sum).trans
      ((calibrated.value X p A z S b cal v.val).trans one)))

variable (U V : PatchOpen X)

/-- The chosen closed subset realizes the minimum image on the union.
It is independent of the splitting, the rational return and the scalar.
One representative realizes both contributions after any further cut. -/
def geometricChart (k : Nat) (e : ReducedInput X p) : Prop :=
  chargedChart X p hp v s U V A z b /\ chartValues X p hp v U V A z b /\
  Exists fun a => Exists fun q => comparesPrimitives X p hp U V e a 0 q /\
    forall D, stratumCut X z D ->
      let T := cutOpen X A U D
      let R := cutOpen X A V D
      let S := Max.max T R
      let h := comparedCut X p hp U V A D q
      let u := signedOnCut X p hp U V A D a
      Exists fun E => stratumCut X z E /\ codimAtLeast X (k+1) E /\
        cutImage X p A S E = allCuts X p A z S /\
        lowMap X p T R h = u /\
        forall g, lowMap X p T R g = u ->
          (Exists fun w => h = g + filteredImage X p T R w) /\
          forall w, h = g + filteredImage X p T R w ->
          forall r : OddReturn X p,
            CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _ ->
          forall F, stratumCut X z F -> E <= F ->
            realizedPair X p A z b T R r g (filteredImage X p T R w) F

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem realize_chart (k : Nat) (hz : Order.coheight z = k)
    (e : ReducedInput X p) (he : reducedBetti X p hp e = v.val)
    (prim : isPrimitive X p hp V e 0) (one : rationalPeriod X p v.val b = 1)
    (chart : chargedChart X p hp v s U V A z b)
    (readings : chartValues X p hp v U V A z b) :
    geometricChart X p hp v s A z b U V k e := by
  have data := chart.2.2 e he prim
  refine Exists.elim data.1 fun a ha => Exists.elim (data.2 a ha).1 fun q hq =>
    And.intro chart (And.intro readings (Exists.intro a (Exists.intro q (And.intro hq ?_))))
  intro D hd T R S h u
  have mem := cut_allCuts X p U V A z b D hd chart.2.1
  have atD := readings D hd
  refine Exists.elim (allCuts_attained X p A z S) fun E pick =>
    Exists.elim atD.1 fun L cal => Exists.elim atD.2.1 fun r ret => ?_
  have m := (atD.2.2 L cal r ret).2.2 e he a q hq
  refine Exists.intro E (And.intro pick.1
    (And.intro (proper_depth X z E pick.1.1 pick.1.2 k hz)
      (And.intro pick.2 (And.intro m.2.1 ?_))))
  intro g hg
  refine And.intro (m.2.2 g hg).1 ?_
  intro w hw r' ret' F hf _
  refine realize_two X p v A z b T R r' one mem g _ ?_ F hf
  rw [<- hw]
  let y : OnMeeting X T R (OddRational X p) := cutOdd X p hp U V q A D
  have eq : CategoryStruct.comp (CategoryStruct.comp y (oddComparison X p)) r' = y := by
    rw [Category.assoc, ret', Category.comp_id]
  have bd := cut_boundary X p hp U V A D e a q hq
  rw [he] at bd
  exact (congrArg (derivedOverlapBoundary X p T R) eq).trans bd

def geometricStratum (k : Nat) : Prop :=
  readingStratum X p hp v s t A z k /\
    Exists fun e => reducedBetti X p hp e = v.val /\
    Exists fun y => Exists fun c => mobileUnit X p v.val A z y c /\
      stratumPrices X p v c /\ (Exists fun d => survives X p k v A z d c) /\
      Exists fun N : PatchOpen X => Membership.mem N y /\ isPrimitive X p hp N e 0 /\
        Exists fun W => geometricChart X p hp v s A z c W N k e

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5300 in
/-- The chart and its transition are obtained from the failed
Hodge statement, including the primitive on the second open. -/
theorem geometric_at_failure (k : Nat) (stall : readingStratum X p hp v s t A z k) :
    geometricStratum X p hp v s t A z k := by
  refine And.intro stall ?_
  have germ := stall.1.1.1
  have hz := germ.1.1.1.2.1.2.1
  refine Exists.elim germ.1.1.2.1 fun e he =>
    Exists.elim stall.2 fun y hy => Exists.elim hy fun c hc =>
    Exists.elim (hc.2.2.2.1 e he) fun N hn =>
    Exists.elim (hc.2.2.2.2 N hn.1) fun W hw => ?_
  exact Exists.intro e (And.intro he (Exists.intro y (Exists.intro c
    (And.intro hc.1 (And.intro hc.2.1 (And.intro hc.2.2.1
      (Exists.intro N (And.intro hn.1 (And.intro hn.2 (Exists.intro W
        (realize_chart X p hp v s A z c W N k hz e he hn.2 hc.1.1 hw.1 hw.2)))))))))))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_geometric_reading_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          geometricStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_reading_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (geometric_at_failure Y q pos w a b D y k hy)))))))))))))))

end
end LegendreTensor.Hodge
