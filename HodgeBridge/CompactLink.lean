/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CompactBoundary

/-!
# A sharp pointwise cost for a link on one compactly carried boundary
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) (p : Nat) (H R : PatchOpen X)

abbrev patchLink :=
  Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj H) (LinkSpace p)

/-- The cost is compared before division, at one actual point of H. -/
def extremeError (g h : patchLink X p H) : Prop :=
  Exists fun y =>
    Norm.norm ((h y).val - (g y).val) = Norm.norm (h y).val + Norm.norm (g y).val /\
    Norm.norm (g y).val < Norm.norm ((h y).val - (g y).val)

set_option maxHeartbeats 1300000 in
private theorem hits_origin (g h : patchLink X p H)
    (diff : Not (homologyMap Rat (2*p-1) g = homologyMap Rat (2*p-1) h)) :
    Exists fun y => Exists fun t : unitInterval =>
      (g y).val + HSMul.hSMul t.val ((h y).val - (g y).val) = 0 := by
  by_contra no
  let A := (Opens.toTopCat (TopCat.of (ComplexPoint X))).obj H
  let line : Prod unitInterval A -> Fin p -> Complex := fun z =>
    (g z.2).val + HSMul.hSMul z.1.val ((h z.2).val - (g z.2).val)
  have cont : Continuous line := by
    have c : Continuous (fun z : Prod unitInterval A => (g z.2).val) :=
      continuous_subtype_val.comp (g.hom.continuous.comp continuous_snd)
    have d : Continuous (fun z : Prod unitInterval A => (h z.2).val) :=
      continuous_subtype_val.comp (h.hom.continuous.comp continuous_snd)
    exact c.add ((continuous_subtype_val.comp continuous_fst).smul (d.sub c))
  have safe (z : Prod unitInterval A) : Not (line z = 0) :=
    fun eq => no (Exists.intro z.2 (Exists.intro z.1 eq))
  have homotopy : Nonempty (TopCat.Homotopy g h) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk
      (fun z => Subtype.mk (line z) (safe z)) (cont.subtype_mk safe)) ?_ ?_)
    next =>
      intro y
      apply Subtype.ext
      change (g y).val + HSMul.hSMul (0 : Real) ((h y).val - (g y).val) = (g y).val
      rw [zero_smul, add_zero]
    next =>
      intro y
      apply Subtype.ext
      change (g y).val + HSMul.hSMul (1 : Real) ((h y).val - (g y).val) = (h y).val
      rw [one_smul, add_comm, sub_add_cancel]
  have same : homologyMap Rat (2*p-1) g = homologyMap Rat (2*p-1) h :=
    congrArg ModuleCat.Hom.hom
      (homotopy.some.congr_homologyMap_singularChainComplexFunctor
        (ModuleCat.of Rat Rat) (2*p-1))
  exact diff same

set_option maxHeartbeats 1300000 in
private theorem extreme_of_distinct (g h : patchLink X p H)
    (diff : Not (homologyMap Rat (2*p-1) g = homologyMap Rat (2*p-1) h)) :
    extremeError X p H g h := by
  refine Exists.elim (hits_origin X p H g h diff) fun y hy =>
    Exists.elim hy fun t ht => Exists.intro y ?_
  let v := (g y).val
  let u := (h y).val
  have hv : HSMul.hSMul t.val (u-v) = -v := eq_neg_of_add_eq_zero_right ht
  have hu : HSMul.hSMul (1-t.val) (u-v) = u := by
    rw [sub_smul, one_smul, hv, sub_neg_eq_add, sub_add_cancel]
  have nv : t.val * Norm.norm (u-v) = Norm.norm v := by
    have e := congrArg Norm.norm hv
    rw [norm_smul, Real.norm_of_nonneg t.property.1, norm_neg] at e
    exact e
  have nu : (1-t.val) * Norm.norm (u-v) = Norm.norm u := by
    have e := congrArg Norm.norm hu
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)] at e
    exact e
  have total : Norm.norm (u-v) = Norm.norm u + Norm.norm v := by
    rw [<- nu, <- nv, <- add_mul, sub_add_cancel, one_mul]
  have pos : 0 < Norm.norm u := norm_pos_iff.mpr (h y).property
  exact And.intro total ((lt_add_of_pos_left (Norm.norm v) pos).trans_eq total.symm)

abbrev pullLink (i : H <= R) (f : patchLink X p R) : patchLink X p H :=
  CategoryStruct.comp ((Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE i)) f

set_option maxHeartbeats 1300000 in
/-- A chart map has zero value on the boundary. Every map chosen
even after seeing the cycle that detects it incurs maximal separation
somewhere on that very carrier. -/
theorem compact_link_cost (i : H <= R) (w : OpenGroup (2*p-1) H)
    (die : openHomologyMap (2*p-1) i w = 0) (f : patchLink X p R) :
    homologyMap Rat (2*p-1) (pullLink X p H R i f) w = 0 /\
    forall g : patchLink X p H, Not (homologyMap Rat (2*p-1) g w = 0) ->
      extremeError X p H g (pullLink X p H R i f) := by
  have zero : homologyMap Rat (2*p-1) (pullLink X p H R i f) w = 0 := by
    unfold pullLink
    rw [homologyMap_comp, LinearMap.comp_apply]
    exact (congrArg (homologyMap Rat (2*p-1) f) die).trans (map_zero _)
  refine And.intro zero ?_
  intro g hg
  exact extreme_of_distinct X p H g _ (fun eq => hg ((DFunLike.congr_fun eq w).trans zero))

end
end LegendreTensor.Hodge
