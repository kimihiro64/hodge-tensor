/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import ProperLevels

/-!
# A unique boundary for each lift and single-level detection
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "thirdIso" : term =>
  return Lean.mkIdent (Lean.Name.str `HomologicalComplex.HomologySequence "quasiIso_\u03c4\u2083")
local macro "cokerPi" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.cokernel "\u03c0")

private theorem quotient_step {A B C D Y : ChainCategory Rat}
    {f : Quiver.Hom A B} {g : Quiver.Hom A C} {l : Quiver.Hom B D} {r : Quiver.Hom C D}
    (po : IsPushout f g l r) (h : Quiver.Hom D Y) [QuasiIso h]
    (k : Quiver.Hom C Y) [Mono k] (t : Quiver.Hom B Y)
    (right : CategoryStruct.comp r h = k) (left : CategoryStruct.comp l h = t)
    (w : CategoryStruct.comp f t = CategoryStruct.comp g k) :
    QuasiIso (cokernel.map f k g t w) := by
  have mr : Mono r := by
    have mk : Mono (CategoryStruct.comp r h) := by rw [right]; infer_instance
    exact mono_of_mono r h
  have row {I J : ChainCategory Rat} (a : Quiver.Hom I J) [Mono a] :
      (ShortComplex.cokernelSequence a).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by change Mono a; infer_instance
      epi_g := by infer_instance }
  have he : CategoryStruct.comp r h = CategoryStruct.comp (CategoryStruct.id C) k := by
    rw [right, Category.id_comp]
  let m := cokernel.map r k _ _ he
  let u : Quiver.Hom (ShortComplex.cokernelSequence r) (ShortComplex.cokernelSequence k) :=
    ShortComplex.homMk (CategoryStruct.id C) h m he.symm (by
      symm
      change CategoryStruct.comp (cokerPi r) m = CategoryStruct.comp h (cokerPi k)
      simp [m])
  have qi : QuasiIso m := thirdIso u (row r) (row k)
    (show QuasiIso (CategoryStruct.id C) by infer_instance) (show QuasiIso h by infer_instance)
  have iso := isIso_cokernel_map_of_isPushout po
  have eq : cokernel.map f k g t w = CategoryStruct.comp (cokernel.map f r g l po.w) m := by
    apply (cancel_epi (cokerPi f)).mp
    simp [m]
    rw [<- Category.assoc, left]
  rw [eq]
  infer_instance

local macro "subIn" : term =>
  return Lean.mkIdent (Lean.Name.str `SSet.Subcomplex "\u03b9")

variable {X : TopCat.{0}}

private abbrev chainIncl {V W : Opens X} (le : V <= W) :=
  rationalChains.map (TopCat.toSSet.map ((Opens.toTopCat X).map (homOfLE le)))

private abbrev carriedIncl {V W : Opens X} (le : V <= W) :=
  subcomplexMap (carried_mono (X := X) (s := (V : Set X)) (t := (W : Set X)) le)

private def carry (V : Opens X) :
    Iso (rationalChains.obj (TopCat.toSSet.obj ((Opens.toTopCat X).obj V)))
      (rationalChains.obj (carried X (V : Set X)).toSSet) :=
  @asIso _ _ _ _ (toCarried X V) (toCarried_iso X V)

private theorem carry_natural {V W : Opens X} (le : V <= W) :
    CategoryStruct.comp (carriedIncl le) (carry W).inv =
      CategoryStruct.comp (carry V).inv (chainIncl le) := by
  apply (cancel_epi (carry V).hom).mp
  let i := TopCat.toSSet.map ((Opens.toTopCat X).map (homOfLE le))
  let j := SSet.Subcomplex.homOfLE (carried_mono (X := X) (s := (V : Set X))
    (t := (W : Set X)) le)
  let a := SSet.Subcomplex.toRange (intoAmbient X (V : Set X))
  let b := SSet.Subcomplex.toRange (intoAmbient X (W : Set X))
  have eq : CategoryStruct.comp a j = CategoryStruct.comp i b := by
    apply (cancel_mono (subIn (carried X (W : Set X)))).mp
    rfl
  have comm : CategoryStruct.comp (toCarried X V) (carriedIncl le) =
      CategoryStruct.comp (chainIncl le) (toCarried X W) := by
    change CategoryStruct.comp (rationalChains.map a) (rationalChains.map j) =
      CategoryStruct.comp (rationalChains.map i) (rationalChains.map b)
    erw [<- CategoryTheory.Functor.map_comp, eq, CategoryTheory.Functor.map_comp]
    rfl
  change CategoryStruct.comp (carry V).hom (carriedIncl le) =
    CategoryStruct.comp (chainIncl le) (carry W).hom at comm
  erw [<- Category.assoc, comm, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    <- Category.assoc, Iso.hom_inv_id, Category.id_comp]

private abbrev joinIncl (V U : Opens X) :
    Quiver.Hom (rationalChains.obj
      (Max.max (carried X (V : Set X)) (carried X (U : Set X))).toSSet)
      (rationalChains.obj (carried X ((Max.max V U : Opens X) : Set X)).toSSet) :=
  subcomplexMap (sup_le (carried_mono (show (V : Set X) <= ((Max.max V U : Opens X) : Set X)
    from fun _ h => Or.inl h)) (carried_mono (show (U : Set X) <=
      ((Max.max V U : Opens X) : Set X) from fun _ h => Or.inr h)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4500 in
private theorem excise (V U : Opens X) :
    QuasiIso ((relativeChainFunctor Rat).map
      (cutMap (show U <= Max.max V U from le_sup_right) le_sup_left)) := by
  let W := Max.max V U
  let i : V <= W := le_sup_left
  let j : U <= W := le_sup_right
  let a : Min.min V U <= V := inf_le_left
  let b : Min.min V U <= U := inf_le_right
  let l := subcomplexMap (show carried X (V : Set X) <=
    Max.max (carried X (V : Set X)) (carried X (U : Set X)) from le_sup_left)
  let r := subcomplexMap (show carried X (U : Set X) <=
    Max.max (carried X (V : Set X)) (carried X (U : Set X)) from le_sup_right)
  have po : IsPushout (carriedIncl a) (carriedIncl b) l r :=
    chainSquare_pushout X (V : Set X) (U : Set X)
  have new : IsPushout (chainIncl a) (chainIncl b)
      (CategoryStruct.comp (carry V).hom l) (CategoryStruct.comp (carry U).hom r) := by
    refine po.of_iso (carry _).symm (carry _).symm (carry _).symm (Iso.refl _)
      (carry_natural a) (carry_natural b) ?_ ?_
    all_goals simp
  let h := CategoryStruct.comp (joinIncl V U) (carry W).inv
  have qi : QuasiIso (joinIncl V U) := smallChains_quasiIso X _ _ V.isOpen U.isOpen
  have qh : QuasiIso h := by unfold h; infer_instance
  have mono : Mono (chainIncl j) := (relativeChainShortComplex_shortExact Rat (nestedPair j)).mono_f
  have hl : CategoryStruct.comp (CategoryStruct.comp (carry V).hom l) h = chainIncl i := by
    have eq : CategoryStruct.comp l (joinIncl V U) = carriedIncl i :=
      subcomplexMap_comp _ _
    unfold h
    erw [Category.assoc, <- Category.assoc l, eq, carry_natural, <- Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  have hr : CategoryStruct.comp (CategoryStruct.comp (carry U).hom r) h = chainIncl j := by
    have eq : CategoryStruct.comp r (joinIncl V U) = carriedIncl j :=
      subcomplexMap_comp _ _
    unfold h
    erw [Category.assoc, <- Category.assoc r, eq, carry_natural, <- Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  exact quotient_step new h (chainIncl j) (chainIncl i) hr hl
    (Arrow.w ((chainPairFunctor Rat).map (cutMap j i))).symm

set_option maxHeartbeats 900000 in
/-- The class upstairs fixes its entire overlap boundary. -/
theorem matched_unique (p : Nat) (hp : 0 < p) (U V : Opens X)
    {z w : OpenGroup (2*p-1) (Min.min V U)} {d : OpenGroup (2*p) (Max.max V U)}
    (hz : matched p hp U V z d) (hw : matched p hp U V w d) : z = w := by
  let f := cutMap (show U <= Max.max V U from le_sup_right) (show V <= Max.max V U from le_sup_left)
  have qi : QuasiIso ((relativeChainFunctor Rat).map f) := excise V U
  have iso := (quasiIsoAt_iff_isIso_homologyMap ((relativeChainFunctor Rat).map f) (2*p)).mp
    (by infer_instance)
  have inj : Function.Injective (relativeHomologyMap Rat (2*p) f) := by
    change Function.Injective (induced (2*p) ((relativeChainFunctor Rat).map f))
    exact (ModuleCat.mono_iff_injective _).mp (by infer_instance)
  refine Exists.elim hz fun a ha => Exists.elim hw fun b hb => ?_
  exact ha.1.symm.trans ((congrArg (lowerBoundary (cutPair V U) p hp)
    (inj (ha.2.trans hb.2.symm))).trans hb.1)

end
end LegendreTensor.Hodge
