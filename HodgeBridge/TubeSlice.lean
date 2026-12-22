/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TubeCost

/-!
# Moving a matched boundary onto one prescribed normal sphere
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

local macro "radiusCancel" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

variable (p : Nat) (hp : 0 < p) (B : TopCat.{0}) [PathConnectedSpace B]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
/-- Once the base reading is zero, every vertical slice gives the same
representative. The constant base term factors through the zero reading. -/
theorem one_fiber (basis : hasPatchBasis B) (c : B)
    (x : Homology Rat (sliceProduct B (LinkSpace p)) (2*p-1))
    (left : homologyMap Rat (2*p-1) (baseMap B (LinkSpace p)) x = 0)
    (pos : 0 < p) :
    homologyMap Rat (2*p-1) (CategoryStruct.comp (normalMap B (LinkSpace p))
      (sliceAtPoint B (LinkSpace p) c)) x = x := by
  let n := 2*p-1
  let L := baseMap B (LinkSpace p)
  let R := normalMap B (LinkSpace p)
  let g := CategoryStruct.comp R (sliceAtPoint B (LinkSpace p) c)
  let h : Quiver.Hom B B := TopCat.ofHom (ContinuousMap.const B c)
  apply sub_eq_zero.mp
  apply joint_normal B basis p pos
  next =>
    have eq : CategoryStruct.comp g L = CategoryStruct.comp L h := rfl
    have act := congrArg (homologyMap Rat n) eq
    rw [homologyMap_comp Rat n g L, homologyMap_comp Rat n L h] at act
    rw [map_sub, left, sub_zero]
    exact (DFunLike.congr_fun act x).trans
      ((congrArg (homologyMap Rat n h) left).trans (map_zero _))
  next =>
    have eq : CategoryStruct.comp g R = R := rfl
    have act := homologyMap_comp Rat n g R
    rw [eq] at act
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun act.symm x)

section Radius

variable (r R : Real) (hr : 0 < r) (big : r < R)

private def radialFactor (t : unitInterval) (z : ProbeSpace p) : Real :=
  (1 - t.val) + t.val * (R / Norm.norm z)

include hr big in
private theorem radius_out (z : ProbeSpace p) (wide : r < Norm.norm z) (t : unitInterval) :
    r < Norm.norm (HSMul.hSMul (radialFactor p R t z) z) := by
  have hz := hr.trans wide
  have nonneg : 0 <= radialFactor p R t z := add_nonneg (sub_nonneg.mpr t.property.2)
    (mul_nonneg t.property.1 (div_nonneg (hr.trans big).le hz.le))
  rw [norm_smul, Real.norm_of_nonneg nonneg, radialFactor, add_mul, mul_assoc,
    radiusCancel _ hz.ne']
  have h : r < Min.min (Norm.norm z) R := lt_min wide big
  refine h.trans_le ?_
  have a := mul_le_mul_of_nonneg_left (min_le_left (Norm.norm z) R)
    (sub_nonneg.mpr t.property.2)
  have b := mul_le_mul_of_nonneg_left (min_le_right (Norm.norm z) R) t.property.1
  have c := add_le_add a b
  rw [<- add_mul, sub_add_cancel, one_mul] at c
  exact c

def spherePoint (big : r < R) (hr : 0 < r) (z : LinkSpace p) : outerRegion p r :=
  Subtype.mk (HSMul.hSMul (R / Norm.norm z.val) z.val) (by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr.trans big).le (norm_nonneg _)),
      radiusCancel _ (norm_ne_zero_iff.mpr z.property)]
    exact big)

theorem spherePoint_norm (z : LinkSpace p) :
    Norm.norm (spherePoint p r R big hr z).val = R := by
  change Norm.norm (HSMul.hSMul (R / Norm.norm z.val) z.val) = R
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr.trans big).le (norm_nonneg _)),
    radiusCancel _ (norm_ne_zero_iff.mpr z.property)]

variable {T : TopCat.{0}} (a : ContinuousMap T B) (q : ContinuousMap T (ProbeSpace p))
    (wide : forall y, r < Norm.norm (q y))
    (back : ContinuousMap (Prod B (outerRegion p r)) T)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2300000 in
include hp in
/-- A class with zero base projection can be moved inside the overlap
to a single sphere of any allowed radius over any chosen base point. -/
theorem move_to_sphere (basis : hasPatchBasis B)
    (recover : forall y, back (a y, Subtype.mk (q y) (wide y)) = y)
    (c : B) (x : Homology Rat T (2*p-1))
    (zero : homologyMap Rat (2*p-1) (TopCat.ofHom a) x = 0)
    (hr : 0 < r) (big : r < R) :
    Exists fun m : Quiver.Hom T T => homologyMap Rat (2*p-1) m x = x /\
      forall y, Exists fun z : outerRegion p r => Norm.norm z.val = R /\ m y = back (c,z) := by
  let E := sliceProduct B (LinkSpace p)
  let n := 2*p-1
  have nz (y) : Not (q y = 0) := norm_pos_iff.mp (hr.trans (wide y))
  let g : Quiver.Hom T E := TopCat.ofHom (ContinuousMap.mk
    (fun y => (a y, Subtype.mk (q y) (nz y)))
    (a.continuous.prodMk (q.continuous.subtype_mk nz)))
  let h := CategoryStruct.comp (normalMap B (LinkSpace p)) (sliceAtPoint B (LinkSpace p) c)
  have left : homologyMap Rat n (baseMap B (LinkSpace p)) (homologyMap Rat n g x) = 0 :=
    (DFunLike.congr_fun (homologyMap_comp Rat n g (baseMap B (LinkSpace p))) x).symm.trans zero
  have eq := one_fiber p B basis c _ left hp
  let v : E -> outerRegion p r := fun z => spherePoint p r R big hr z.2
  have cv : Continuous v := by
    have d : Continuous (fun z : E => z.2.val) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.div d.norm
      (fun z => norm_ne_zero_iff.mpr z.2.property)).smul d).subtype_mk _
  let f : Quiver.Hom E T := TopCat.ofHom (back.comp
    (ContinuousMap.mk (fun z => (z.1, v z)) (continuous_fst.prodMk cv)))
  let u : Prod unitInterval T -> outerRegion p r := fun z => Subtype.mk _
    (radius_out p r R hr big _ (wide z.2) z.1)
  have cu : Continuous u := by
    have d := q.continuous.comp (continuous_snd (X := unitInterval))
    have b := continuous_subtype_val.comp (continuous_fst (Y := T) (X := unitInterval))
    exact (((continuous_const.sub b).add (b.mul (continuous_const.div d.norm
      (fun z => norm_ne_zero_iff.mpr (nz z.2))))).smul d).subtype_mk _
  have hom : Nonempty (TopCat.Homotopy (CategoryStruct.id T) (CategoryStruct.comp g f)) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk
      (fun z => back (a z.2, u z))
      (back.continuous.comp ((a.continuous.comp continuous_snd).prodMk cu))) ?_ ?_)
    next =>
      intro y
      have at0 : u (0,y) = Subtype.mk (q y) (wide y) := by
        apply Subtype.ext
        change HSMul.hSMul (radialFactor p R 0 (q y)) (q y) = q y
        simp [radialFactor]
      change back (a y, u (0,y)) = y
      rw [at0, recover]
    next =>
      intro y
      have at1 : u (1,y) = v (g y) := by
        apply Subtype.ext
        change HSMul.hSMul (radialFactor p R 1 (q y)) (q y) =
          HSMul.hSMul (R / Norm.norm (q y)) (q y)
        simp [radialFactor]
      change back (a y, u (1,y)) = back (a y, v (g y))
      rw [at1]
  have same : homologyMap Rat n (CategoryStruct.id T) =
      homologyMap Rat n (CategoryStruct.comp g f) :=
    congrArg ModuleCat.Hom.hom
      (hom.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)
  rw [homologyMap_id, homologyMap_comp] at same
  refine Exists.intro (CategoryStruct.comp g (CategoryStruct.comp h f)) (And.intro ?_ ?_)
  next =>
    rw [homologyMap_comp, homologyMap_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    exact (congrArg (homologyMap Rat n f) eq).trans (DFunLike.congr_fun same.symm x)
  next => intro y; exact Exists.intro (v (g y)) (And.intro (spherePoint_norm p r R hr big _) rfl)

end Radius
end
end LegendreTensor.Hodge
