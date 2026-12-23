/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LowerSeparation

/-!
# The calibrated scalar on the two contributions after a proper cut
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
    (U V : PatchOpen X) (A : Closeds X.left) (z : X.left) (b : PeriodDomain X p)
    (D : Closeds X.left)

def signedOnCut (a : LowerInput X p hp U) :
    OnMeeting X (cutOpen X A U D) (cutOpen X A V D) (OddLower X p) :=
  CategoryStruct.comp (openIn X
    (show Min.min (cutOpen X A U D) (cutOpen X A V D) <= U from
      inf_le_left.trans inf_le_left)) (lowerReading X p hp U a)

def comparedCut (q : OverlapInput X p hp U V) :
    OnMeeting X (cutOpen X A U D) (cutOpen X A V D) (OddForms X p) :=
  CategoryStruct.comp (cutOdd X p hp U V q A D) (oddComparison X p)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
theorem cut_low (e : ReducedInput X p) (a : LowerInput X p hp U)
    (q : OverlapInput X p hp U V) (comp : comparesPrimitives X p hp U V e a 0 q) :
    lowMap X p (cutOpen X A U D) (cutOpen X A V D) (comparedCut X p hp U V A D q) =
      signedOnCut X p hp U V A D a := by
  let B := cutOpen X A U D
  let C := cutOpen X A V D
  let i : B <= U := inf_le_left
  let j : C <= V := inf_le_left
  let m := inf_le_inf i j
  have same : cutOdd X p hp U V q A D = CategoryStruct.comp (openIn X m) q := by
    unfold cutOdd restrictOdd restrictFirst
    erw [<- Category.assoc, openIn_trans]
  have act : CategoryStruct.comp (oddComparison X p) ((oddFunctor X p).map (lowerProjection X p)) =
      (oddFunctor X p).map (compareLow X p) :=
    ((oddFunctor X p).map_comp (fieldToHolomorphicDeRhamComplexInt Rat X)
      (lowerProjection X p)).symm
  change CategoryStruct.comp (CategoryStruct.comp (cutOdd X p hp U V q A D) (oddComparison X p))
    ((oddFunctor X p).map (lowerProjection X p)) = _
  erw [Category.assoc (cutOdd X p hp U V q A D) (oddComparison X p), act, same,
    Category.assoc (openIn X m) q, zero_side_value X p hp U V e a q comp,
    <- Category.assoc (openIn X m), openIn_trans]
  rfl

variable (B C : PatchOpen X) (P : FormReading X p B C)

/-- Every choice of a lower lift yields an exact sum at the
given reading. A later split on either side costs zero. -/
def measuredUnit (h : OnMeeting X B C (OddForms X p))
    (u : OnMeeting X B C (OddLower X p)) : Prop :=
  P h = 1 /\ lowMap X p B C h = u /\
  forall g, lowMap X p B C g = u ->
    (Exists fun w => h = g + filteredImage X p B C w) /\
    forall w, h = g + filteredImage X p B C w ->
      P g + P (filteredImage X p B C w) = 1 /\
      (P g = 0 -> P (filteredImage X p B C w) = 1 /\
        Not (splitLater X B C A z (filteredImage X p B C w)))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem measure_unit (die : forall g, splitLater X B C A z g -> P g = 0)
    (h : OnMeeting X B C (OddForms X p)) (u : OnMeeting X B C (OddLower X p))
    (one : P h = 1) (low : lowMap X p B C h = u) :
    measuredUnit X p A z B C P h u := by
  refine And.intro one (And.intro low ?_)
  intro g hg
  have zero : lowMap X p B C (h-g) = 0 := by rw [map_sub, low, hg, sub_self]
  constructor
  next =>
    refine Exists.elim (lift_odd_forms X p B C (h-g) zero) fun w hw => Exists.intro w ?_
    have eq : filteredImage X p B C w = h-g := hw
    rw [eq, add_comm, sub_add_cancel]
  next =>
    intro w hw
    have sum := (map_add P g (filteredImage X p B C w)).symm.trans ((congrArg P hw.symm).trans one)
    refine And.intro sum ?_
    intro no
    rw [no, zero_add] at sum
    exact And.intro sum (fun split => one_ne_zero (sum.symm.trans (die _ split)))

def chartValues : Prop :=
  forall D, stratumCut X z D ->
    let T := cutOpen X A U D
    let R := cutOpen X A V D
    (Exists fun L => calibrated X p A z (Max.max T R) b L) /\
    (Exists fun r : OddReturn X p =>
      CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _) /\
    forall L, calibrated X p A z (Max.max T R) b L ->
    forall r : OddReturn X p, CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _ ->
      let F := returnedValue X p T R L r
      (forall g, splitLater X T R A z g -> F g = 0) /\
      separatedValue X p T R F /\
      forall e, reducedBetti X p hp e = v.val ->
      forall a q, comparesPrimitives X p hp U V e a 0 q ->
        measuredUnit X p A z T R F (comparedCut X p hp U V A D q)
          (signedOnCut X p hp U V A D a)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5500 in
theorem values_on_chart (one : rationalPeriod X p v.val b = 1)
    (chart : chargedChart X p hp v s U V A z b) : chartValues X p hp v U V A z b := by
  intro D hd
  let T := cutOpen X A U D
  let R := cutOpen X A V D
  have mem := cut_allCuts X p U V A z b D hd chart.2.1
  refine And.intro (choose_calibrated X p A z _ b mem) (And.intro (odd_retraction X p) ?_)
  intro L cal r ret
  have die := returned_dies X p T R A z b L r cal
  refine And.intro die (And.intro (separate_value X p T R _) ?_)
  intro e he a q hq
  have bd := cut_boundary X p hp U V A D e a q hq
  rw [he] at bd
  have val := returned_global X p T R A z b L r cal ret (cutOdd X p hp U V q A D) v.val bd
  exact measure_unit X p A z T R _ die _ _ (val.trans one) (cut_low X p hp U V A D e a q hq)

/-- The same period-one observer and arithmetic tests throughout.
At each cut the evaluation precedes the analytic representatives. -/
def readingStratum (k : Nat) : Prop :=
  cutStratum X p hp v s t A z k /\
  Exists fun y => Exists fun c => mobileUnit X p v.val A z y c /\
    stratumPrices X p v c /\ (Exists fun d => survives X p k v A z d c) /\
    (forall e, reducedBetti X p hp e = v.val ->
      Exists fun N : PatchOpen X => Membership.mem N y /\ isPrimitive X p hp N e 0) /\
    forall N : PatchOpen X, Membership.mem N y ->
      Exists fun W => chargedChart X p hp v s W N A z c /\
        chartValues X p hp v W N A z c

set_option maxHeartbeats 1550000 in
set_option maxRecDepth 5300 in
theorem readings_at_failure (k : Nat) (stall : cutStratum X p hp v s t A z k) :
    readingStratum X p hp v s t A z k := by
  refine Exists.elim stall.2 fun y hy => Exists.elim hy fun c hc =>
    And.intro stall (Exists.intro y (Exists.intro c (And.intro hc.1 (And.intro hc.2.1
      (And.intro hc.2.2.1 (And.intro hc.2.2.2.1 ?_))))))
  intro N hn
  refine Exists.elim (hc.2.2.2.2 N hn) fun W hw => Exists.intro W
    (And.intro hw (values_on_chart X p hp v s W N A z c hc.1.1 hw))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_reading_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          readingStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_cut_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (readings_at_failure Y q pos w a b D y k hy)))))))))))))))

end
end LegendreTensor.Hodge
