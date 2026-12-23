/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredCarrier
import SideObstruction

/-!
# A fixed analytic germ before measuring the cost of the annuli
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
    (e : ReducedInput X p)

/-- Choose the primitive on U before any center. Every primitive
works for this description. One comparison map is fixed everywhere. -/
def germControl (r : FromReduced X p hp) : Prop :=
  (Exists fun a => isPrimitive X p hp U e a) /\
  forall a, isPrimitive X p hp U e a ->
    (fromPrimitive X p hp U e r = 0 ->
      Exists fun b : Quiver.Hom (openSource X U) (OddForms X p) =>
      forall V q, comparesPrimitives X p hp U V e a 0 q ->
        forall J (h : J <= V),
        complexMatch X p hp U J (restrictOdd X p hp U V q h) (oneCorrection X p U J b)) /\
    forall y : ComplexPoint X,
      Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
        Membership.mem V y /\ isPrimitive X p hp V e 0 /\
        (Exists fun q => comparesPrimitives X p hp U V e a 0 q) /\
        forall J (h : J <= V), fromPrimitive X p hp J e r = 0 /\
        forall q, comparesPrimitives X p hp U V e a 0 q ->
          ((Exists fun b => complexMatch X p hp U J (restrictOdd X p hp U V q h) b) <->
            clearsSides X p U J (onFiltered X p (Max.max U J) s))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
theorem control_germ (pair : filteredPair X p v s t) (quiet : quietOn X p v.val U)
    (image : reducedBetti X p hp e = v.val) (r : FromReduced X p hp)
    (hr : relatesBoundary X p hp r) : germControl X p hp s U e r := by
  have eq : filteredToDeRhamCohomology X p (2*p : Nat) s =
      fieldToDeRhamCohomologyLinear Rat X (2*p) (reducedBetti X p hp e) := by
    rw [image]
    exact pair.1
  refine And.intro ((quiet_iff_primitive X p hp U e).mp ?_) ?_
  next => rw [image]; exact quiet
  intro a ha
  constructor
  next =>
    intro zero
    refine Exists.elim (fixed_correction X p hp U e a r hr ha zero)
      fun d hd => Exists.intro d hd.2
  next =>
    intro y
    refine Exists.elim (zero_primitive_near X Top.top y p hp e trivial)
      fun V hv => Exists.intro V (And.intro hv.1 (And.intro hv.2.2 (And.intro
        (compare_primitives X p hp U V e a 0 ha hv.2.2) ?_)))
    intro J h
    have zb := hv.2.2
    unfold isPrimitive at zb
    rw [zero_comp] at zb
    have vanish : fromPrimitive X p hp V e r = 0 := by
      unfold fromPrimitive
      rw [<- zb, zero_comp]
    refine And.intro ?_ (fun q comp =>
      match_iff_clears X p hp U V J e a q ha hv.2.2 comp h s eq)
    rw [<- fromPrimitive_natural X p hp V e r J h, vanish, comp_zero]

/-- On the chosen annulus it is enough to return one filtered
lift of each match to the two sides. The choice of return is local. -/
def localReturn (J : Opens (TopCat.of (ComplexPoint X))) (u : OverlapInput X p hp U J) : Prop :=
  forall b, complexMatch X p hp U J u b ->
    Exists fun w => filteredImage X p U J w = correctedImage X p hp U J u b /\
      Exists fun r : OddReturn X p =>
        CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _ /\
        fromSides X U J (CategoryStruct.comp (filteredImage X p U J w) r)

/-- This cover uses a single reduced representative and a single
primitive on U. Choose one proper central level at each relevant
point, then test the original filtered witness at cofinal radii. -/
def germCover (a : LowerInput X p hp U) : Prop :=
  forall y : ComplexPoint X, (Exists fun O => Exists fun f => punctureAt X z y O f) ->
    Exists fun V : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem V y /\ isPrimitive X p hp V e 0 /\
      Exists fun q => comparesPrimitives X p hp U V e a 0 q /\
      Exists fun O => Exists fun f => punctureAt X z y O f /\
      Exists fun R : Real => 0 < R /\
        forall d : Real, 0 < d -> d <= R ->
        Exists fun l : Real => 0 < l /\ l < d /\
          let J := fullAnnulus X V A y O f l R
          ((Exists fun r => relatesBoundary X p hp r /\ fromPrimitive X p hp U e r = 0) \/
            clearsSides X p U J (onFiltered X p (Max.max U J) s)) /\
          localReturn X p hp U J (restrictOdd X p hp U V q (J := J) inf_le_left)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem support_from_side_boundary (pair : filteredPair X p v s t)
    (maximal : maximalQuiet X p v.val A z U)
    (below : Order.coheight z < dim X.left) (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v.val (patchPush X p A u) = 1)
    (image : reducedBetti X p hp e = v.val)
    (a : LowerInput X p hp U) (ha : isPrimitive X p hp U e a)
    (cover : germCover X p hp s U A z e a) :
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
  apply support_from_filtered X p hp v U A z maximal below k hz u unit
  intro y puncture
  refine Exists.elim (cover y puncture) fun V hv => Exists.elim hv.2.2 fun q hq =>
    Exists.elim hq.2 fun O ho => Exists.elim ho fun f hf =>
    Exists.elim hf.2 fun R hr => Exists.intro O (Exists.intro f (And.intro hf.1
      (Exists.intro V (And.intro hv.1 (Exists.intro R (And.intro hr.1 ?_))))))
  intro d hd le
  refine Exists.elim (hr.2 d hd le) fun l hl => Exists.intro l
    (And.intro hl.1 (And.intro hl.2.1 (Exists.intro e (And.intro image
      (Exists.intro a (And.intro ha (Exists.intro 0 (And.intro hv.2.1
        (Exists.intro q (And.intro hq.1 ?_))))))))))
  let J := fullAnnulus X V A y O f l R
  have h : J <= V := inf_le_left
  let w := restrictOdd X p hp U V q h
  have matched : Exists fun b => complexMatch X p hp U J w b := by
    refine Or.elim hl.2.2.1 ?_ ?_
    next =>
      intro vanish
      refine Exists.elim vanish fun r hr =>
        Exists.elim (fixed_correction X p hp U e a r hr.1 ha hr.2) fun g hg =>
        Exists.intro _ (hg.2 V q hq.1 J h)
    next =>
      intro clear
      have eq := pair.1
      rw [<- image] at eq
      exact (match_iff_clears X p hp U V J e a q ha hv.2.1 hq.1 h s eq).mpr clear
  refine Exists.elim matched fun b hb => Exists.intro b (And.intro hb ?_)
  intro w' hw' persist
  refine Exists.elim (hl.2.2.2 b hb) fun m hm =>
    Exists.elim hm.2 fun r hr => persist.2 r hr.1 ?_
  rw [hw', <- hm.1]
  exact hr.2

def germStratum (k : Nat) : Prop :=
  filteredStratum X p hp v s t A z k /\
  Exists fun r => relatesBoundary X p hp r /\
    forall W, thinCarrier X p v.val A z W ->
      forall d, reducedBetti X p hp d = v.val ->
      germControl X p hp s W d r /\
      forall a, isPrimitive X p hp W d a -> Not (germCover X p hp s W A z d a)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5500 in
theorem germs_at_failure (pair : filteredPair X p v s t)
    (below : p < dim X.left) (k : Nat) (small : k < p)
    (stall : filteredStratum X p hp v s t A z k) :
    germStratum X p hp v s t A z k := by
  refine Exists.elim (boundary_comparison X p hp) fun r hr =>
    And.intro stall (Exists.intro r (And.intro hr ?_))
  intro W thin d hd
  refine And.intro (control_germ X p hp v s t W d pair thin.1.2.2.1 hd r hr) ?_
  intro a ha cover
  refine Exists.elim (stall.2 W thin).2 fun y hy =>
    Exists.elim hy.2 fun b hb => Exists.elim (LinearMap.mem_range.mp hb.1.1) fun u hu => ?_
  have one : rationalPeriod X p v.val (patchPush X p A u) = 1 :=
    (congrArg (rationalPeriod X p v.val) hu).trans hb.1.2.1
  have hz := stall.1.1.2.1.2.1
  have lt : Order.coheight z < dim X.left := by
    rw [hz]
    exact ENat.natCast_lt_natCast.mpr (small.trans below)
  refine Exists.elim (support_from_side_boundary X p hp v s t W A z d pair thin.1 lt k hz u one
    hd a ha cover) fun D hD => ?_
  exact (drop_iff_unstable X p k A).mp
    (Exists.intro D (And.intro hD.2.1 hD.2.2.2.1)) stall.1.1.1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_side_boundary_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          germStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_filtered_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (germs_at_failure Y q pos w a b D y hb.1 h.1 k hk.1 hy)))))))))))))))

end
end LegendreTensor.Hodge
