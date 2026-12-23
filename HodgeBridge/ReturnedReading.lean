/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OverlapReading

/-!
# A scalar test for all later restrictions of the transition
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
    (p : Nat) (hp : 0 < p) (U V : PatchOpen X)
    (A : Closeds X.left) (z : X.left) (b : PeriodDomain X p)

abbrev FormReading := AddMonoidHom (OnMeeting X U V (OddForms X p)) Rat

theorem meetCut (D : Closeds X.left) :
    Min.min (cutOpen X A U D) (cutOpen X A V D) <= Min.min U V :=
  inf_le_inf inf_le_left inf_le_left

def splitLater {Y : AnalyticDerived X} (w : OnMeeting X U V Y) : Prop :=
  Exists fun D => stratumCut X z D /\
    fromSides X (cutOpen X A U D) (cutOpen X A V D)
      (CategoryStruct.comp (openIn X (meetCut X U V A D)) w)

variable (L : AddMonoidHom (EvenReading X p (Max.max U V)) Rat)
    (r : OddReturn X p)

set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4900 in
def returnedValue : FormReading X p U V where
  toFun w := L (derivedOverlapBoundary X p U V (CategoryStruct.comp w r))
  map_zero' := by
    rw [zero_comp]
    have zero : derivedOverlapBoundary X p U V 0 = 0 :=
      derivedOverlapBoundary_sides X p U V 0 (Exists.intro 0 (by rw [comp_zero]; rfl))
    rw [zero, map_zero]
  map_add' := by
    intro w u
    rw [Preadditive.add_comp, derivedOverlapBoundary_add, map_add]

variable (cal : calibrated X p A z (Max.max U V) b L)
    (ret : CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5400 in
set_option backward.isDefEq.respectTransparency false in
include cal in
theorem returned_dies (w : OnMeeting X U V (OddForms X p)) (split : splitLater X U V A z w) :
    returnedValue X p U V L r w = 0 := by
  refine Exists.elim split fun D hd => ?_
  let i : cutOpen X A U D <= U := inf_le_left
  let j : cutOpen X A V D <= V := inf_le_left
  let k := sup_le_sup i j
  let q := CategoryStruct.comp w r
  have zero : derivedOverlapBoundary X p (cutOpen X A U D) (cutOpen X A V D)
      (CategoryStruct.comp (openIn X (inf_le_inf i j)) q) = 0 := by
    apply derivedOverlapBoundary_sides
    refine Exists.elim hd.2 fun s hs => Exists.intro (CategoryStruct.comp s r) ?_
    unfold q
    erw [<- Category.assoc, hs, Category.assoc]
  erw [derivedOverlapBoundary_natural X p U V q i j] at zero
  have a : cutOpen X A (Max.max U V) D <= Max.max (cutOpen X A U D) (cutOpen X A V D) := by
    intro y hy
    exact Or.elim hy.1 (fun h => Or.inl (And.intro h hy.2)) (fun h => Or.inr (And.intro h hy.2))
  refine calibrated.dies X p A z (Max.max U V) b cal (derivedOverlapBoundary X p U V q) D hd.1 ?_
  rw [show openIn X (inf_le_left : cutOpen X A (Max.max U V) D <= Max.max U V) =
    CategoryStruct.comp (openIn X a) (openIn X k) from (openIn_trans X a k).symm]
  erw [Category.assoc, zero, comp_zero]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4900 in
include cal ret in
theorem returned_global (q : OnMeeting X U V (OddRational X p)) (v : AmbientClass X (2*p))
    (h : derivedOverlapBoundary X p U V q = rationalArrow X p (Max.max U V) v) :
    returnedValue X p U V L r (CategoryStruct.comp q (oddComparison X p)) =
      rationalPeriod X p v b := by
  change L (derivedOverlapBoundary X p U V
    (CategoryStruct.comp (CategoryStruct.comp q (oddComparison X p)) r)) = _
  rw [Category.assoc, ret, Category.comp_id, h]
  exact calibrated.value X p A z _ b cal v

variable (D : Closeds X.left)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5200 in
set_option backward.isDefEq.respectTransparency false in
theorem cut_boundary (e : ReducedInput X p) (a : LowerInput X p hp U)
    (q : OverlapInput X p hp U V) (comp : comparesPrimitives X p hp U V e a 0 q) :
    derivedOverlapBoundary X p (cutOpen X A U D) (cutOpen X A V D) (cutOdd X p hp U V q A D) =
      rationalArrow X p (Max.max (cutOpen X A U D) (cutOpen X A V D)) (reducedBetti X p hp e) := by
  let i : cutOpen X A U D <= U := inf_le_left
  let j : cutOpen X A V D <= V := inf_le_left
  unfold cutOdd restrictOdd restrictFirst
  erw [derivedOverlapBoundary_second X p (cutOpen X A U D) V _ j,
    derivedOverlapBoundary_first X p U V q i, transition_boundary X p hp U V q e a 0 comp,
    rationalArrow_natural, rationalArrow_natural]

set_option maxHeartbeats 1500000 in
theorem cut_allCuts (hd : stratumCut X z D)
    (lifts : forall E, stratumCut X z E ->
      carriesUnit X p (cutOpen X A U E) b (cutOpen X A V E)) :
    Membership.mem (allCuts X p A z (Max.max (cutOpen X A U D) (cutOpen X A V D))) b := by
  let T := Max.max (cutOpen X A U D) (cutOpen X A V D)
  refine Exists.elim (allCuts_attained X p A z T) fun E he => ?_
  let F := Max.max D E
  have i : Max.max (cutOpen X A V F) (cutOpen X A U F) <= cutOpen X A T E := by
    have left := outside_le X (sup_le_sup (le_refl A) (le_sup_left : D <= F))
    have right := outside_le X (sup_le_sup (le_refl A) (le_sup_right : E <= F))
    intro y hy
    exact Or.elim hy
      (fun h => And.intro (Or.inr (And.intro h.1 (left h.2))) (right h.2))
      (fun h => And.intro (Or.inl (And.intro h.1 (left h.2))) (right h.2))
  apply he.2.le
  refine Exists.elim (lifts F (cut_join X z hd he.1))
    fun d h => Exists.intro (openHomologyMap (2*p) i d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i le_top) d).symm.trans h

end
end LegendreTensor.Hodge
