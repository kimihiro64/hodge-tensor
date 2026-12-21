/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PeriodLabels

/-!
# A finite family of representatives for both projections

The representatives are chosen before the Hodge class. Their images
span only the joint projection image. No finiteness of the homology
of the complement itself is needed.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

abbrev ProductTest (Z : Closeds (productSpace X X).left) :=
  Homology Rat (productComplement X X Z) (2*p)

def projectionPair (Z : Closeds (productSpace X X).left) :
    LinearMap (RingHom.id Rat) (ProductTest X p Z) (Prod (PeriodDomain X p) (PeriodDomain X p)) :=
  (homologyMap Rat (2*p) (complementProjection X X Z X (firstProjection X X))).prod
    (homologyMap Rat (2*p) (complementProjection X X Z X (secondProjection X X)))

/-- The samples span the actual image, with both projections read together. -/
def spansProjections (Z : Closeds (productSpace X X).left) {n : Nat}
    (C : Fin n -> ProductTest X p Z) : Prop :=
  Submodule.span Rat (Set.range fun i => (projectionPair X p Z).rangeRestrict (C i)) = Top.top

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1400000 in
theorem finite_projections (Z : Closeds (productSpace X X).left) :
    Exists fun n : Nat => Exists fun C : Fin n -> ProductTest X p Z =>
      spansProjections X p Z C /\ n <= 2 * Module.finrank Rat (PeriodDomain X p) := by
  have finite : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let F := projectionPair X p Z
  let n := Module.finrank Rat (LinearMap.range F)
  let B := Module.finBasis Rat (LinearMap.range F)
  have lift (i : Fin n) : Exists fun x => F.rangeRestrict x = B i := by
    apply LinearMap.mem_range.mp
    rw [LinearMap.range_rangeRestrict]
    exact Submodule.mem_top
  let C := fun i => (lift i).choose
  refine Exists.intro n (Exists.intro C (And.intro ?_ ?_))
  next =>
    have eq : (fun i => F.rangeRestrict (C i)) = B := funext (fun i => (lift i).choose_spec)
    change Submodule.span Rat (Set.range fun i => F.rangeRestrict (C i)) = Top.top
    rw [eq]
    exact B.span_eq
  next =>
    have le := Submodule.finrank_le (LinearMap.range F)
    rw [Module.finrank_prod] at le
    exact le.trans_eq (two_mul _).symm

/-- The two by two minor of the rational periods of the two actual inputs. -/
def pairMinor (v : hodgeClasses Rat X p) (Z : Closeds (productSpace X X).left)
    (a b : ProductTest X p Z) : Rat :=
  projectedBit X p v Z a false * projectedBit X p v Z b true -
    projectedBit X p v Z a true * projectedBit X p v Z b false

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3800 in
theorem projected_pair (v : hodgeClasses Rat X p) (Z : Closeds (productSpace X X).left)
    (c : ProductTest X p Z) :
    projectedBit X p v Z c false = rationalPeriod X p v.val (projectionPair X p Z c).1 /\
    projectedBit X p v Z c true = rationalPeriod X p v.val (projectionPair X p Z c).2 := by
  simp only [projectedBit, Bool.false_eq_true, ite_false, ite_true,
    jointPeriods_apply, Submodule.coe_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add]
  exact And.intro rfl rfl

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1800000 in
private theorem relation_zero (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val))
    (Z : Closeds (productSpace X X).left) (hz : codimAtLeast (productSpace X X) p Z)
    {n : Nat} (C : Fin n -> ProductTest X p Z) (span : spansProjections X p Z C)
    (s t : Rat) (zero : forall i, s * projectedBit X p v Z (C i) false +
      t * projectedBit X p v Z (C i) true = 0) : s = 0 /\ t = 0 := by
  let F := projectionPair X p Z
  let L := rationalPeriod X p v.val
  let fst := LinearMap.fst Rat (PeriodDomain X p) (PeriodDomain X p)
  let snd := LinearMap.snd Rat (PeriodDomain X p) (PeriodDomain X p)
  let h := ((HSMul.hSMul s (L.comp fst)) + HSMul.hSMul t (L.comp snd)).comp
    (LinearMap.range F).subtype
  have vanish : Submodule.span Rat (Set.range fun i => F.rangeRestrict (C i)) <=
      LinearMap.ker h := by
    apply Submodule.span_le.mpr
    intro x hx
    refine Exists.elim hx (fun i hi => ?_)
    rw [<- hi]
    apply LinearMap.mem_ker.mpr
    have e := zero i
    rw [(projected_pair X p v Z (C i)).1, (projected_pair X p v Z (C i)).2] at e
    exact e
  have all (c : ProductTest X p Z) : s * L (F c).1 + t * L (F c).2 = 0 := by
    have top : (Top.top : Submodule Rat (LinearMap.range F)) <= LinearMap.ker h :=
      le_trans (le_of_eq span.symm) vanish
    exact LinearMap.mem_ker.mp (show Membership.mem (LinearMap.ker h) (F.rangeRestrict c)
      from top Submodule.mem_top)
  refine Exists.elim (normalized_observer X p v bad) (fun a ha => ?_)
  have empty : liftsEverywhere X p 0 := fun _ _ => Exists.intro 0 (map_zero _)
  have one : L a = 1 := ha.2
  constructor
  next =>
    refine Exists.elim (joint_observer X p hp a 0 ha.1 empty Z hz) (fun c hc => ?_)
    have first : (F c).1 = a := hc.1
    have second : (F c).2 = 0 := hc.2
    have e := all c
    rw [first, second, one, map_zero, mul_one, mul_zero, add_zero] at e
    exact e
  next =>
    refine Exists.elim (joint_observer X p hp 0 a empty ha.1 Z hz) (fun c hc => ?_)
    have first : (F c).1 = 0 := hc.1
    have second : (F c).2 = a := hc.2
    have e := all c
    rw [first, second, one, map_zero, mul_one, mul_zero, zero_add] at e
    exact e

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1600000 in
/-- Every spanning sample contains an invertible two-column test if
the chosen Hodge class is nonalgebraic. -/
theorem nonzero_pair (hp : 0 < p) (v : hodgeClasses Rat X p)
    (bad : Not (Membership.mem (algebraicCycleClassSpan X p) v.val))
    (Z : Closeds (productSpace X X).left) (hz : codimAtLeast (productSpace X X) p Z)
    {n : Nat} (C : Fin n -> ProductTest X p Z) (span : spansProjections X p Z C) :
    Exists fun i => Exists fun j => Not (pairMinor X p v Z (C i) (C j) = 0) := by
  have ind := relation_zero X p hp v bad Z hz C span
  have some : Exists fun i => Not (projectedBit X p v Z (C i) false = 0) := by
    by_contra! h
    exact one_ne_zero (ind 1 0 (fun i => by rw [h i, mul_zero, zero_mul, add_zero])).1
  refine Exists.elim some (fun i hi => ?_)
  refine Exists.intro i ?_
  by_contra! singular
  apply hi
  refine (ind (-projectedBit X p v Z (C i) true) (projectedBit X p v Z (C i) false) ?_).2
  intro j
  rw [neg_mul, add_comm, <- sub_eq_add_neg]
  exact singular j

end
end LegendreTensor.Hodge
