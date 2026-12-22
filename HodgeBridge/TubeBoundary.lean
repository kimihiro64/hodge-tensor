/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import RoundLink

/-!
# Recovering a transition from its normal coordinate on a tube
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

/-- Exterior of the closed normal ball. -/
abbrev outerRegion (p : Nat) (r : Real) :=
  Subtype (fun z : ProbeSpace p => r < Norm.norm z)

section Exterior

variable (p : Nat) (r : Real)

local macro "pushCancel" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

private def expand (t : unitInterval) (z : ProbeSpace p) :=
  HSMul.hSMul (Max.max (1 : Real) (t.val * (r+1) / Norm.norm z)) z

private theorem expand_cont {D : Type} [TopologicalSpace D]
    (t : D -> unitInterval) (v : D -> ProbeSpace p) (ht : Continuous t) (hv : Continuous v)
    (nz : forall z, Not (v z = 0)) : Continuous (fun z => expand p r (t z) (v z)) :=
  (continuous_const.max (((continuous_subtype_val.comp ht).mul continuous_const).div hv.norm
    (fun z => norm_ne_zero_iff.mpr (nz z)))).smul hv

private theorem expand_le (t : unitInterval) (z : ProbeSpace p) :
    Norm.norm z <= Norm.norm (expand p r t z) := by
  rw [expand, norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)

private theorem expand_out (z : ProbeSpace p) (nz : Not (z = 0)) :
    r < Norm.norm (expand p r 1 z) := by
  have pos := norm_pos_iff.mpr nz
  have le := mul_le_mul_of_nonneg_right
    (le_max_right (1 : Real) ((r+1) / Norm.norm z)) pos.le
  rw [pushCancel _ pos.ne'] at le
  rw [expand, norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  change r < Max.max (1 : Real) (1 * (r+1) / Norm.norm z) * Norm.norm z
  rw [one_mul]
  exact (lt_add_one r).trans_le le

variable {T B : TopCat.{0}} [PathConnectedSpace B]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
private theorem outer_joint (hp : 0 < p) (basis : hasPatchBasis B)
    (a : ContinuousMap T B) (q : ContinuousMap T (ProbeSpace p))
    (wide : forall y, r < Norm.norm (q y)) (nz : forall y, Not (q y = 0))
    (back : ContinuousMap (Prod B (outerRegion p r)) T)
    (recover : forall y, back (a y, Subtype.mk (q y) (wide y)) = y)
    (b : Homology Rat T (2*p-1))
    (left : homologyMap Rat (2*p-1) (TopCat.ofHom a) b = 0)
    (right : homologyMap Rat (2*p-1) (exteriorMap q {0} nz) b = 0) : b = 0 := by
  let E := sliceProduct B (LinkSpace p)
  let g : Quiver.Hom T E := TopCat.ofHom (ContinuousMap.mk
    (fun y => (a y, Subtype.mk (q y) (nz y)))
    (a.continuous.prodMk (q.continuous.subtype_mk nz)))
  let n := 2*p-1
  have both : homologyMap Rat n g b = 0 := by
    apply joint_normal B basis p hp
    next =>
      exact (DFunLike.congr_fun (homologyMap_comp Rat n g (baseMap B (LinkSpace p))) b).symm.trans
        left
    next =>
      exact (DFunLike.congr_fun (homologyMap_comp Rat n g (normalMap B (LinkSpace p))) b).symm.trans
        right
  let v : E -> outerRegion p r :=
    fun z => Subtype.mk _ (expand_out p r z.2.val z.2.property)
  have cv : Continuous v := (expand_cont p r (fun _ => 1) (fun z : E => z.2.val)
    continuous_const (continuous_subtype_val.comp continuous_snd) (fun z => z.2.property)).subtype_mk _
  let f : Quiver.Hom E T := TopCat.ofHom (back.comp
    (ContinuousMap.mk (fun z => (z.1, v z)) (continuous_fst.prodMk cv)))
  let u : Prod unitInterval T -> outerRegion p r := fun z => Subtype.mk _
    ((wide z.2).trans_le (expand_le p r z.1 (q z.2)))
  have cu : Continuous u := (expand_cont p r Prod.fst (fun z : Prod unitInterval T => q z.2)
    continuous_fst (q.continuous.comp continuous_snd) (fun z => nz z.2)).subtype_mk _
  have hom : Nonempty (TopCat.Homotopy (CategoryStruct.id T) (CategoryStruct.comp g f)) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk
      (fun z => back (a z.2, u z))
      (back.continuous.comp ((a.continuous.comp continuous_snd).prodMk cu))) ?_ ?_)
    next =>
      intro y
      have eq : u (0,y) = Subtype.mk (q y) (wide y) := by
        apply Subtype.ext
        change expand p r 0 (q y) = q y
        simp [expand]
      change back (a y, u (0,y)) = y
      rw [eq, recover]
    next => intro y; rfl
  have same : homologyMap Rat n (CategoryStruct.id T) =
      homologyMap Rat n (CategoryStruct.comp g f) :=
    congrArg ModuleCat.Hom.hom
      (hom.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)
  rw [homologyMap_id, homologyMap_comp] at same
  exact (DFunLike.congr_fun same b).trans
    ((congrArg (homologyMap Rat n f) both).trans (map_zero _))

end Exterior

variable (X : CycleBase) (p : Nat) (U V : Opens (TopCat.of (ComplexPoint X)))
    (q : ContinuousMap V (ProbeSpace p))

/-- Only the base coordinate must extend to V. On the overlap the
two coordinates admit a continuous left inverse on the full exterior. -/
def normalTube : Prop :=
  Exists fun B : TopCat.{0} => PathConnectedSpace B /\ hasPatchBasis B /\
  Exists fun a : ContinuousMap V B => Exists fun r : Real => 0 < r /\
  Exists fun wide : forall y, r < Norm.norm (overlapTuple X p V q U y) =>
  Exists fun back : ContinuousMap (Prod B (outerRegion p r))
    ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (Min.min V U)) =>
    forall y, back (a (Subtype.mk y.val y.property.1),
      Subtype.mk (overlapTuple X p V q U y) (wide y)) = y

theorem tube_gap (tube : normalTube X p U V q) :
    forall a, Membership.mem ({0} : Set (ProbeSpace p)) a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a) := by
  refine Exists.elim tube fun B hb => Exists.elim hb.2.2 fun a ha =>
    Exists.elim ha fun r hr => Exists.elim hr.2 fun h _ => ?_
  have bound : closure (Set.range (overlapTuple X p V q U)) <=
      {w | r <= Norm.norm w} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro z hz
    refine Exists.elim hz fun y hy => ?_
    rw [<- hy]
    exact (h y).le
  intro z hz cl
  have eq : z = 0 := hz
  have bad : r <= Norm.norm z := bound cl
  rw [eq, norm_zero] at bad
  exact (not_le_of_gt hr.1) bad

local macro "normalExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

set_option maxHeartbeats 1500000 in
/-- The base projection dies on the patch. Hence the normal coordinate
alone detects every nonzero matched boundary, for all positive p. -/
theorem tube_boundary (hp : 0 < p) (tube : normalTube X p U V q)
    (b : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))
    (matchB : matched p hp U V b d)
    (zero : exteriorReading X p V q U {0} (tube_gap X p U V q tube) b = 0) :
    b = 0 := by
  refine Exists.elim tube fun B hb => Exists.elim hb.2.2 fun a ha =>
    Exists.elim ha fun r hr => Exists.elim hr.2 fun wide hw => Exists.elim hw fun back eq => ?_
  have path : PathConnectedSpace B := hb.1
  let Y := TopCat.of (ComplexPoint X)
  let j := (Opens.toTopCat Y).map (homOfLE (show Min.min V U <= V from inf_le_left))
  let t := overlapTuple X p V q U
  have nz : forall y, Not (t y = 0) := fun y e =>
    tube_gap X p U V q tube _ e (subset_closure (Set.mem_range_self y))
  have killed : homologyMap Rat (2*p-1) j b = 0 := by
    refine Exists.elim matchB fun w hw => ?_
    rw [<- hw.1]
    let P := cutPair V U
    have ex := normalExact (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
      (by change 2*p-1+1 = 2*p; omega)
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
    exact (he _).mpr (Exists.intro w rfl)
  refine outer_joint p r hp hb.2.1 (a.comp j.hom) t wide nz back eq b ?_ zero
  exact (DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) j (TopCat.ofHom a)) b).trans
    ((congrArg (homologyMap Rat (2*p-1) (TopCat.ofHom a)) killed).trans (map_zero _))

end
end LegendreTensor.Hodge
