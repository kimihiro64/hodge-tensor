/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OverlapBoundary

/-!
# Detecting a common homology class on an open intersection
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "middleExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2082")

private theorem induced_injective {A B : ChainCategory Rat}
    (n : Nat) (f : Quiver.Hom A B) [QuasiIso f] :
    Function.Injective (induced n f) := by
  have iso := (quasiIsoAt_iff_isIso_homologyMap f n).mp (by infer_instance)
  exact (ModuleCat.mono_iff_injective _).mp (by infer_instance)

set_option backward.isDefEq.respectTransparency false in
private theorem common_chain_class {A B C D : ChainCategory Rat}
    (f : Quiver.Hom A B) (g : Quiver.Hom A C)
    (h : Quiver.Hom B D) (k : Quiver.Hom C D)
    (comm : CategoryStruct.comp f h = CategoryStruct.comp g k)
    (short : (chainRow f g h k comm).ShortExact)
    (n : Nat) (b : B.homology n) (c : C.homology n)
    (same : induced n h b = induced n k c) :
    Exists fun a : A.homology n => induced n f a = b := by
  let i := biprod.inl (X := B) (Y := C)
  let j := biprod.inr (X := B) (Y := C)
  let p := biprod.fst (X := B) (Y := C)
  let z := induced n i b - induced n j c
  have zero : induced n (biprod.desc h k) z = 0 := by
    unfold z i j
    rw [map_sub, <- LinearMap.comp_apply, <- LinearMap.comp_apply,
      <- induced_comp, <- induced_comp, biprod.inl_desc, biprod.inr_desc, same, sub_self]
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (middleExact short n)
  refine Exists.elim ((ex z).mp zero) fun a ha => Exists.intro a ?_
  have hz : induced n p z = b := by
    unfold z i j p
    rw [map_sub, <- LinearMap.comp_apply, <- LinearMap.comp_apply,
      <- induced_comp, <- induced_comp, biprod.inl_fst, biprod.inr_fst]
    simp [induced]
  have eq : induced n (biprod.lift f (-g)) a = z := ha
  erw [<- eq, <- LinearMap.comp_apply, <- induced_comp] at hz
  unfold p at hz
  rw [biprod.lift_fst] at hz
  exact hz

variable {X : TopCat.{0}} (n : Nat) (B C : Opens X)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4300 in
set_option backward.isDefEq.respectTransparency false in
/-- Pull back equality on the union to an actual class on the overlap. -/
theorem shared_open_class (b : OpenGroup n B) (c : OpenGroup n C)
    (same : openHomologyMap n (show B <= Max.max B C from le_sup_left) b =
      openHomologyMap n (show C <= Max.max B C from le_sup_right) c) :
    Exists fun a : OpenGroup n (Min.min B C) =>
      openHomologyMap n (show Min.min B C <= B from inf_le_left) a = b := by
  let s := (B : Set X)
  let t := (C : Set X)
  let h := subcomplexMap (le_sup_left (a := carried X s) (b := carried X t))
  let k := subcomplexMap (le_sup_right (a := carried X s) (b := carried X t))
  let f := subcomplexMap (carried_mono (X := X) (s := Min.min s t) (t := s) inf_le_left)
  let g := subcomplexMap (carried_mono (X := X) (s := Min.min s t) (t := t) inf_le_right)
  let j := subcomplexMap (sup_le (carried_mono (X := X) (s := s)
    (t := Max.max s t) le_sup_left) (carried_mono (s := t) le_sup_right))
  have qi : QuasiIso j := smallChains_quasiIso X s t B.isOpen C.isOpen
  have eq : induced n h (induced n (toCarried X B) b) =
      induced n k (induced n (toCarried X C) c) := by
    apply induced_injective n j
    have left := DFunLike.congr_fun (toCarried_natural n
      (show B <= Max.max B C from le_sup_left)) b
    have right := DFunLike.congr_fun (toCarried_natural n
      (show C <= Max.max B C from le_sup_right)) c
    erw [<- LinearMap.comp_apply (induced n j), <- induced_comp,
      <- LinearMap.comp_apply (induced n j), <- induced_comp]
    unfold h k j
    rw [subcomplexMap_comp, subcomplexMap_comp]
    exact left.trans ((congrArg (induced n (toCarried X (Max.max B C))) same).trans right.symm)
  have com := subcomplexMap_square (carried_mono (X := X) (s := Min.min s t)
    (t := s) inf_le_left) (le_sup_left (b := carried X t))
    (carried_mono (s := Min.min s t) (t := t) inf_le_right) le_sup_right
  have sh : (chainRow f g h k com).ShortExact := smallRow_shortExact X s t
  have iso := toCarried_iso X (Min.min B C)
  have isoB := toCarried_iso X B
  refine Exists.elim (common_chain_class f g h k com sh n _ _ eq) fun a ha =>
    Exists.elim (induced_onto n (toCarried X (Min.min B C)) a) fun w hw =>
    Exists.intro w ?_
  apply induced_injective n (toCarried X B)
  have nat := DFunLike.congr_fun (toCarried_natural n
    (show Min.min B C <= B from inf_le_left)) w
  erw [LinearMap.comp_apply, LinearMap.comp_apply, hw] at nat
  exact nat.symm.trans ha

end
end LegendreTensor.Hodge
