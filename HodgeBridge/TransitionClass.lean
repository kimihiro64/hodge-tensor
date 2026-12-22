/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SectionLinks

/-!
# Rational cohomology classes of the transition
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (A : Closeds X.left) (z : X.left)

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))
    (x : ComplexPoint X)

/-- All groups in the transition comparison are actual singular
cohomology groups on analytic opens. -/
abbrev linkClass (W : Opens (TopCat.of (ComplexPoint X))) :=
  Cohomology Rat ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj W) (2*p-1)

def linkDual (W : Opens (TopCat.of (ComplexPoint X))) (a : linkClass X p W) :
    Module.Dual Rat (OpenGroup (2*p-1) W) :=
  cohomologyEquivDualHomology Rat ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj W)
    (2*p-1) a

def linkRestrict {S W : Opens (TopCat.of (ComplexPoint X))} (h : S <= W) :=
  cohomologyMap Rat (2*p-1) ((Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE h))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem link_pairing {S W : Opens (TopCat.of (ComplexPoint X))} (h : S <= W)
    (a : linkClass X p W) (y : OpenGroup (2*p-1) S) :
    linkDual X p S (linkRestrict X p h a) y =
      linkDual X p W a (openHomologyMap (2*p-1) h y) :=
  cohomologyEquivDualHomology_cohomologyMap Rat (2*p-1) _ a y

variable (a : linkClass X p (Min.min V U))

/-- This transition class evaluates all matched lifts of the
restriction to the union. -/
def readsTransition : Prop :=
  overlapReading p hp U V (onUnion X p U V v) (linkDual X p (Min.min V U) a)

theorem transition_class [ContractibleSpace V] (quiet : quietOn X p v U) :
    Exists fun c => readsTransition X p v hp U V c := by
  refine Exists.elim (transition_exists X p v hp U V quiet) fun T ht =>
    Exists.elim ((cohomologyEquivDualHomology Rat
      ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (Min.min V U))
      (2*p-1)).surjective T) fun c hc => Exists.intro c ?_
  have e : linkDual X p (Min.min V U) c = T := hc
  unfold readsTransition
  rw [e]
  exact ht

/-- After restricting to the smaller overlap the transition is a
sum of cohomology classes coming from the two patches. -/
def splitOnPatch (P : Opens (TopCat.of (ComplexPoint X))) (le : P <= V) : Prop :=
  Exists fun f : linkClass X p P => Exists fun g : linkClass X p U =>
    linkRestrict X p (inf_le_inf le (le_refl U)) a =
      linkRestrict X p (show Min.min P U <= P from inf_le_left) f +
        linkRestrict X p (show Min.min P U <= U from inf_le_right) g

set_option maxHeartbeats 1400000 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem split_kills_link (P : Opens (TopCat.of (ComplexPoint X))) (le : P <= V)
    (split : splitOnPatch X p U V a P le)
    (y : OpenGroup (2*p-1) (Min.min P U))
    (left : openHomologyMap (2*p-1) (show Min.min P U <= P from inf_le_left) y = 0)
    (right : openHomologyMap (2*p-1) (show Min.min P U <= U from inf_le_right) y = 0) :
    linkDual X p (Min.min V U) a
      (openHomologyMap (2*p-1) (inf_le_inf le le_rfl) y) = 0 := by
  refine Exists.elim split fun f hf => Exists.elim hf fun g hg => ?_
  rw [<- link_pairing, hg]
  have add (c d : linkClass X p (Min.min P U)) :
      linkDual X p (Min.min P U) (c+d) y =
        linkDual X p (Min.min P U) c y + linkDual X p (Min.min P U) d y := by
    unfold linkDual
    rw [map_add, LinearMap.add_apply]
  rw [add, link_pairing, link_pairing, left, right, map_zero, map_zero, add_zero]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4000 in
/-- A split transition on one smaller patch expands the quiet
open to its entire union with that patch. -/
theorem quiet_of_split (read : readsTransition X p v hp U V a)
    (P : Opens (TopCat.of (ComplexPoint X))) (le : P <= V)
    (split : splitOnPatch X p U V a P le) : quietOn X p v (Max.max P U) := by
  intro d
  let b : PeriodDomain X p :=
    openHomologyMap (2*p) (show Max.max P U <= Top.top from le_top) d
  refine Exists.elim (excise_link X p hp U V P le d b rfl) fun y hy => ?_
  exact (read_link X p v hp U V (linkDual X p (Min.min V U) a) read b _
    hy.2.2).symm.trans (split_kills_link X p U V a P le split y hy.1 hy.2.1)

end
end LegendreTensor.Hodge
