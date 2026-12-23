/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AmbientReadout

/-!
# Compatible vector measurements in the order used by the transition class
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (hp : 0 < p) (U : PatchOpen X)
    (P : chargeReturn X p U) (V : PatchOpen X) [ContractibleSpace V]

/-- Use the actual pair (V, V intersect U), then map directly to the
ambient pair. The retraction is chosen just once. -/
def chargeRead :
    LinearMap (RingHom.id Rat) (OpenGroup (2*p-1) (Min.min V U)) (chargeSpace X p U) := by
  have ct : ContractibleSpace (cutPair V U).fst := inferInstanceAs (ContractibleSpace V)
  let m := cutMap (show U <= Top.top from le_top) (show V <= Top.top from le_top)
  exact P.comp ((relativeHomologyMap Rat (2*p) m).comp
    (overlapBoundary (cutPair V U) p hp).symm.toLinearMap)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
/-- The vector readout agrees on nested charts for every cycle,
including those for which no matched lift has been specified. -/
theorem charge_natural (W : PatchOpen X) [ContractibleSpace W] (le : W <= V)
    (w : OpenGroup (2*p-1) (Min.min W U)) :
    chargeRead X p hp U P V (openHomologyMap (2*p-1) (inf_le_inf le le_rfl) w) =
      chargeRead X p hp U P W w := by
  let Y := TopCat.of (ComplexPoint X)
  have cw : ContractibleSpace (cutPair W U).fst := inferInstanceAs (ContractibleSpace W)
  have cv : ContractibleSpace (cutPair V U).fst := inferInstanceAs (ContractibleSpace V)
  let a := (overlapBoundary (cutPair W U) p hp).symm w
  let m : Quiver.Hom (cutPair W U) (cutPair V U) :=
    openInclusionPairMap Y (homOfLE inf_le_left) (homOfLE inf_le_left)
      (homOfLE le) (homOfLE (inf_le_inf le le_rfl))
  let j := cutMap (show U <= Top.top from le_top) (show V <= Top.top from le_top)
  let k := cutMap (show U <= Top.top from le_top) (show W <= Top.top from le_top)
  let e := overlapBoundary (cutPair V U) p hp
  have fromW : lowerBoundary (cutPair W U) p hp a = w :=
    (overlapBoundary (cutPair W U) p hp).apply_symm_apply w
  have atV : openHomologyMap (2*p-1) (inf_le_inf le (le_refl U)) w =
      e (relativeHomologyMap Rat (2*p) m a) := by
    rw [<- fromW]
    exact boundary_map m p hp a
  change P (relativeHomologyMap Rat (2*p) j (e.symm
    (openHomologyMap (2*p-1) (inf_le_inf le (le_refl U)) w))) =
      P (relativeHomologyMap Rat (2*p) k a)
  have eq : CategoryStruct.comp m j = k := rfl
  rw [atV, e.symm_apply_apply, <- eq, relativeHomologyMap_comp, LinearMap.comp_apply]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem charge_matched (ret : retractsCharges X p U P)
    (w : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))
    (matchD : matched p hp U V w d) :
    chargeRead X p hp U P V w = chargeMap X p U
      (openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d) := by
  have cv : ContractibleSpace (cutPair V U).fst := inferInstanceAs (ContractibleSpace V)
  let e := overlapBoundary (cutPair V U) p hp
  let i : U <= Max.max V U := le_sup_right
  let j := cutMap i (show V <= Max.max V U from le_sup_left)
  let k := cutMap (show U <= Top.top from le_top) (show V <= Top.top from le_top)
  let l : Max.max V U <= Top.top := le_top
  let r : Quiver.Hom (nestedPair i) (ambientPair X U) :=
    openInclusionPairMap (TopCat.of (ComplexPoint X)) (homOfLE le_top) (homOfLE i)
      (homOfLE l) (homOfLE le_rfl)
  refine Exists.elim matchD fun a ha => ?_
  have boundary : e a = w := ha.1
  have eq : CategoryStruct.comp j r = k := rfl
  have hit : relativeHomologyMap Rat (2*p) j a =
    (relativeHomologyProjection Rat (nestedPair i) (2*p)).hom d := ha.2
  change P (relativeHomologyMap Rat (2*p) k (e.symm w)) = _
  rw [<- boundary, e.symm_apply_apply, <- eq, relativeHomologyMap_comp, LinearMap.comp_apply,
    hit, relativeProjection_natural]
  exact ret (openHomologyMap (2*p) l d)

set_option maxHeartbeats 1300000 in
theorem charge_transition (ret : retractsCharges X p U P)
    (l : Module.Dual Rat (chargeSpace X p U)) (read : readsCharges X p v U l) :
    Exists fun a => readsTransition X p v hp U V a /\
      linkDual X p (Min.min V U) a = l.comp (chargeRead X p hp U P V) := by
  let T := l.comp (chargeRead X p hp U P V)
  refine Exists.elim ((cohomologyEquivDualHomology Rat
    ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (Min.min V U))
    (2*p-1)).surjective T) fun a ha => ?_
  have eq : linkDual X p (Min.min V U) a = T := ha
  refine Exists.intro a (And.intro ?_ eq)
  intro w d h
  rw [eq]
  exact (congrArg l (charge_matched X p hp U P V ret w d h)).trans (read _)

end
end LegendreTensor.Hodge
