/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ReturnedReading

/-!
# Separating the lower and filtered contributions to one reading
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] (p : Nat)
    (U V : PatchOpen X) (P : FormReading X p U V)

local instance oddAdditive : (oddFunctor X p).Additive := by
  unfold oddFunctor
  infer_instance

abbrev LowReading := AddMonoidHom (OnMeeting X U V (OddLower X p)) Rat

def lowMap : AddMonoidHom (OnMeeting X U V (OddForms X p)) (OnMeeting X U V (OddLower X p)) where
  toFun h := CategoryStruct.comp h ((oddFunctor X p).map (lowerProjection X p))
  map_zero' := zero_comp
  map_add' := by intro f g; rw [Preadditive.add_comp]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5500 in
theorem filtered_in_kernel (w : OnMeeting X U V (OddFiltered X p)) :
    lowMap X p U V (filteredImage X p U V w) = 0 := by
  change CategoryStruct.comp (CategoryStruct.comp w
    ((oddFunctor X p).map (hodgeFilteredDeRhamInclusion X p)))
    ((oddFunctor X p).map (lowerProjection X p)) = 0
  unfold lowerProjection
  erw [Category.assoc, <- CategoryTheory.Functor.map_comp, cokernel.condition,
    CategoryTheory.Functor.map_zero, comp_zero]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5300 in
private theorem same_price
    (zero : forall w, P (filteredImage X p U V w) = 0)
    (f g : OnMeeting X U V (OddForms X p)) (eq : lowMap X p U V f = lowMap X p U V g) :
    P f = P g := by
  have die : lowMap X p U V (f-g) = 0 := by
    rw [map_sub, eq, sub_self]
  refine Exists.elim (lift_odd_forms X p U V (f-g) die) fun w hw => ?_
  have h := zero w
  unfold filteredImage at h
  erw [hw, map_sub] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5500 in
/-- A reading which annihilates the filtered part can be
computed entirely on lower forms. -/
theorem read_lower (zero : forall w, P (filteredImage X p U V w) = 0) :
    Exists fun L : LowReading X p U V => forall h, L (lowMap X p U V h) = P h := by
  let T := lowMap X p U V
  let G := T.range
  have src (x : G) : Exists fun u => T u = x.val := x.property
  let c (x : G) := P (src x).choose
  have eq (x : G) (u) (h : T u = x.val) : c x = P u :=
    same_price X p U V P zero _ _ ((src x).choose_spec.trans h.symm)
  let a : AddMonoidHom G Rat :=
    { toFun := c
      map_zero' := (eq 0 0 (map_zero T)).trans (map_zero P)
      map_add' := by
        intro x y
        refine (eq (x+y) ((src x).choose + (src y).choose) ?_).trans (map_add P _ _)
        change T ((src x).choose + (src y).choose) = x.val + y.val
        rw [map_add, (src x).choose_spec, (src y).choose_spec] }
  have inj : Function.Injective G.subtype := fun _ _ h => Subtype.ext h
  refine Exists.elim ((Module.Baer.of_divisible Rat).extension_property_addMonoidHom
    G.subtype inj a) fun L extend => Exists.intro L ?_
  intro h
  let g : G := Subtype.mk (T h) (Exists.intro h rfl)
  exact (DFunLike.congr_fun extend g).trans (eq g h rfl)

def scaleLift (w : OnMeeting X U V (OddFiltered X p)) (c : Complex) :
    OnMeeting X U V (OddFiltered X p) :=
  CategoryStruct.comp w ((oddFunctor X p).map (hodgeFilteredDeRhamComplexScalar X p c))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5400 in
set_option backward.isDefEq.respectTransparency false in
private theorem scale_value (w : OnMeeting X U V (OddFiltered X p)) (c : Complex) :
    filteredImage X p U V (scaleLift X p U V w c) =
      CategoryStruct.comp (filteredImage X p U V w)
        ((oddFunctor X p).map (scalarHolomorphicDeRhamComplexInt X c)) := by
  have eq : CategoryStruct.comp (hodgeFilteredDeRhamComplexScalar X p c)
      (hodgeFilteredDeRhamInclusion X p) =
      CategoryStruct.comp (hodgeFilteredDeRhamInclusion X p)
        (scalarHolomorphicDeRhamComplexInt X c) :=
    HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion
      (ComplexShape.embeddingUpIntGE (p : Int)) (scalarHolomorphicDeRhamComplexInt X c)
  unfold filteredImage scaleLift
  rw [Category.assoc, Category.assoc, <- CategoryTheory.Functor.map_comp,
    <- CategoryTheory.Functor.map_comp, eq]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalize inside the actual filtered complex. No scalar action
on arbitrary derived arrows is assumed. -/
theorem normalize_filtered (w : OnMeeting X U V (OddFiltered X p))
    (ne : Not (P (filteredImage X p U V w) = 0)) :
    Exists fun t => P (filteredImage X p U V t) = 1 := by
  let f : AddMonoidHom Complex Rat :=
    AddMonoidHom.mk' (fun c => P (filteredImage X p U V (scaleLift X p U V w c))) (by
      intro c d
      rw [scale_value, scalarHolomorphicDeRhamComplexInt_add,
        CategoryTheory.Functor.map_add, Preadditive.comp_add, map_add, scale_value, scale_value])
  let a := P (filteredImage X p U V w)
  have atOne : f 1 = a := by
    change P (filteredImage X p U V (scaleLift X p U V w 1)) = a
    unfold a
    rw [scale_value, scalarHolomorphicDeRhamComplexInt_one,
      CategoryTheory.Functor.map_id, Category.comp_id]
  let c : Complex := HSMul.hSMul (Inv.inv a) (1 : Complex)
  refine Exists.intro (scaleLift X p U V w c) ?_
  change f c = 1
  have val : f c = HSMul.hSMul (Inv.inv a) (f 1) :=
    map_smul f.toRatLinearMap (Inv.inv a) (1 : Complex)
  rw [val, atOne, smul_eq_mul]
  exact (mul_comm _ _).trans ((div_eq_mul_inv a a).symm.trans (div_self ne))

/-- One choice before all unit inputs. In the second branch a
single filtered class works for every such input. The remainder
need not come from the two opens separately. -/
def separatedValue : Prop :=
  (Exists fun L : LowReading X p U V =>
    forall h, L (lowMap X p U V h) = P h) \/
  Exists fun w => P (filteredImage X p U V w) = 1 /\
    forall h, P h = 1 ->
      Exists fun g => lowMap X p U V g = lowMap X p U V h /\
        P g = 0 /\ h = g + filteredImage X p U V w

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5500 in
theorem separate_value : separatedValue X p U V P := by
  by_cases all : forall w, P (filteredImage X p U V w) = 0
  next => exact Or.inl (read_lower X p U V P all)
  next =>
    refine Or.inr ?_
    refine Exists.elim (not_forall.mp all) fun w hw =>
      Exists.elim (normalize_filtered X p U V P w hw) fun t ht =>
      Exists.intro t (And.intro ht ?_)
    intro h unit
    refine Exists.intro (h-filteredImage X p U V t)
      (And.intro ?_ (And.intro ?_ (sub_add_cancel h _).symm))
    next => rw [map_sub, filtered_in_kernel, sub_zero]
    next => rw [map_sub, unit, ht, sub_self]

end
end LegendreTensor.Hodge
