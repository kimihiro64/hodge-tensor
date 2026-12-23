/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AnalyticCarrier
import FilteredCorrection

/-!
# A filtered obstruction on every sufficiently wide regular annulus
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
    (p : Nat) (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (A : Closeds X.left) (z : X.left) (x : ComplexPoint X) (c : PeriodDomain X p)
    (O : X.left.Opens) (f : LocalSection X O)

private def levelRange (S : Set Real) (op : IsOpen S) :
    Opens (TopCat.of (ComplexPoint X)) :=
  Opens.mk _ (Point.isOpen_overOpen_inter_preimage (X := X) O f
    (Set.preimage (fun t : Complex => dist t (Point.evaluate O f x)) S)
      (op.preimage (continuous_id.dist continuous_const)))

/-- The whole annulus in the given chart, with A removed. -/
def fullAnnulus (l R : Real) :=
  Min.min V (Min.min (outside X A) (levelRange X x O f (Set.Ioo l R) isOpen_Ioo))

set_option maxHeartbeats 1500000 in
theorem jointLift.full_annuli (lift : jointLift X p A z U x c)
    (reg : punctureAt X z x O f) (hx : Membership.mem V x)
    (R : Real) (pos : 0 < R) :
    Exists fun d : Real => 0 < d /\ d <= R /\
      forall l : Real, 0 < l -> l < d ->
        carriesUnit X p U c (fullAnnulus X V A x O f l R) := by
  have h : Membership.mem (bandChart X V O) x := And.intro hx reg.1
  refine Exists.elim (jointLift.annulus X p U A z x c O f (bandChart X V O) Bot.bot
    lift reg h (fun m => m) R pos) fun a ha =>
    Exists.elim ha.2 fun J hj =>
      Exists.intro (Min.min a R) (And.intro (lt_min ha.1 pos) (And.intro (min_le_right _ _) ?_))
  intro l _hl small
  have sub : J <= fullAnnulus X V A x O f l R := by
    intro y hy
    have inJ := hj.1 hy
    have rad := hj.2.1 y hy
    exact And.intro inJ.1.1 (And.intro
      (And.intro trivial (fun m => inJ.2.2 (Or.inl m)))
      (And.intro inJ.1.2 (And.intro ((small.trans_le (min_le_left _ _)).trans rad.1) rad.2)))
  refine Exists.elim hj.2.2 fun b hb => ?_
  let le := sup_le_sup sub (le_refl U)
  refine Exists.intro (openHomologyMap (2*p) le b) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) le le_top) b).symm.trans hb

variable (e : ReducedInput X p) (a : LowerInput X p hp U) (b : LowerInput X p hp V)
    (q : OverlapInput X p hp U V) {J : Opens (TopCat.of (ComplexPoint X))}

def restrictOdd (h : J <= V) : OverlapInput X p hp U J :=
  CategoryStruct.comp (openIn X (inf_le_inf (le_refl U) h)) q

/-- All complex corrections, and the particular rational
remainders from the two initial primitives, on the same open. -/
def filteredTest (h : J <= V) : Prop :=
  let u := restrictOdd X p hp U V q h
  (forall s, complexMatch X p hp U J u s ->
    (Exists fun w => filteredImage X p U J w = correctedImage X p hp U J u s) /\
    forall w, filteredImage X p U J w = correctedImage X p hp U J u s ->
      persistentFiltered X p U J w) /\
  forall r, matchedLower X p hp U V a b h r ->
    Exists fun w => filteredImage X p U J w =
      CategoryStruct.comp (oddCorrection X p hp U V q h r) (oddComparison X p) /\
      persistentFiltered X p U J w

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
theorem filtered_on_patch (comp : comparesPrimitives X p hp U V e a b q)
    (one : rationalPeriod X p (reducedBetti X p hp e) c = 1)
    (h : J <= V) (lift : carriesUnit X p U c J) :
    filteredTest X p hp U V a b q h := by
  have no := charged_nonsplit X p hp U V e a b q comp h c one lift
  have ns : Not (fromSides X U J (restrictOdd X p hp U V q h)) := by
    intro split
    refine Exists.elim split fun l hl => no (Exists.intro l hl.symm)
  constructor
  next =>
    intro s m
    exact persistent_of_match X p hp U J _ s ns m
  next =>
    intro r hr
    exact filtered_of_remainder X p hp U J _
      (remainder_of_match X p hp U V e a b q comp h no r hr)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5500 in
/-- For fixed outer radius the same threshold works for every
representative, pair of primitives, transition and correction. -/
theorem filtered_threshold (lift : jointLift X p A z U x c)
    (reg : punctureAt X z x O f) (hx : Membership.mem V x)
    (R : Real) (hr : 0 < R) :
    Exists fun d : Real => 0 < d /\ d <= R /\
      forall l : Real, 0 < l -> l < d ->
        let W := fullAnnulus X V A x O f l R
        carriesUnit X p U c W /\
        forall e, rationalPeriod X p (reducedBetti X p hp e) c = 1 ->
        forall a b q, comparesPrimitives X p hp U V e a b q ->
          filteredTest X p hp U V a b q (J := W) inf_le_left := by
  refine Exists.elim (jointLift.full_annuli X p U V A z x c O f lift reg hx R hr)
    fun d hd => Exists.intro d (And.intro hd.1 (And.intro hd.2.1 ?_))
  intro l hl lt
  have unit := hd.2.2 l hl lt
  refine And.intro unit ?_
  intro e one a b q comp
  exact filtered_on_patch X p hp U V c e a b q comp one inf_le_left unit

end
end LegendreTensor.Hodge
