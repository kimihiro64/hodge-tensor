/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BarrierTest

/-!
# Splitting a difference of homology classes across two patches
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "cokerProjectionNat" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Limits.coker "\u03c0")

set_option maxHeartbeats 800000 in
theorem project_relative_map {P Q : TopPair.{0}} (f : Quiver.Hom P Q) (n : Nat)
    (y : Homology Rat P.fst n) :
    relativeHomologyMap Rat n f ((relativeHomologyProjection Rat P n).hom y) =
    (relativeHomologyProjection Rat Q n).hom (homologyMap Rat n (TopPair.Hom.fst f) y) := by
  have comm : CategoryStruct.comp (relativeChainProjection Rat P)
      ((relativeChainFunctor Rat).map f) =
      CategoryStruct.comp (Arrow.Hom.right ((chainPairFunctor Rat).map f))
        (relativeChainProjection Rat Q) :=
    ((cokerProjectionNat (ChainCategory Rat)).naturality ((chainPairFunctor Rat).map f)).symm
  have eq := congrArg (induced n) comm
  have left := induced_comp n (relativeChainProjection Rat P) ((relativeChainFunctor Rat).map f)
  have right := induced_comp n (Arrow.Hom.right ((chainPairFunctor Rat).map f))
    (relativeChainProjection Rat Q)
  exact DFunLike.congr_fun (left.symm.trans (eq.trans right)) y

private theorem project_zero_onto (P : TopPair.{0}) :
    Function.Surjective (relativeHomologyProjection Rat P 0).hom := by
  have epi : Epi (relativeChainProjection Rat P) :=
    (relativeChainShortComplex_shortExact Rat P).epi_g
  have ee : Epi (relativeHomologyProjection Rat P 0) := by
    apply HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    intro j
    change Not (j + 1 = 0)
    omega
  exact (ModuleCat.epi_iff_surjective _).mp ee

variable {Y : TopCat.{0}}

variable (r : Quiver.Hom Y Y)

/-- Membership in a saturated open depends only on the retracted point. -/
def saturated (W : Opens Y) : Prop :=
  forall t : Y, Membership.mem W (r t) <-> Membership.mem W t

variable {r} {T W R : Opens Y}

theorem saturated.inf (ht : saturated r T) (hw : saturated r W) :
    saturated r (Min.min T W) :=
  fun t => and_congr (ht t) (hw t)

theorem saturated.sup (ht : saturated r T) (hw : saturated r W) :
    saturated r (Max.max T W) :=
  fun t => or_congr (ht t) (hw t)

def onPatch (hw : saturated r W) :
    Quiver.Hom ((Opens.toTopCat Y).obj W) ((Opens.toTopCat Y).obj W) :=
  TopCat.ofHom (ContinuousMap.mk (fun x => Subtype.mk (r x.val) ((hw x.val).mpr x.property))
    ((r.hom.continuous.comp continuous_subtype_val).subtype_mk _))

theorem patch_natural (n : Nat) (hw : saturated r W) (hr : saturated r R)
    (i : W <= R) (x : OpenGroup n W) :
    openHomologyMap n i (homologyMap Rat n (onPatch hw) x) =
      homologyMap Rat n (onPatch hr) (openHomologyMap n i x) := by
  let j := (Opens.toTopCat Y).map (homOfLE i)
  have eq : CategoryStruct.comp (onPatch hw) j = CategoryStruct.comp j (onPatch hr) := rfl
  have act := congrArg (homologyMap Rat n) eq
  rw [homologyMap_comp, homologyMap_comp] at act
  exact DFunLike.congr_fun act x

private def actPair (h : W <= R) (hw : saturated r W) (hr : saturated r R) :
    Quiver.Hom (nestedPair h) (nestedPair h) :=
  TopPair.ofHom (onPatch hr) (onPatch hw) rfl

set_option maxHeartbeats 900000 in
private theorem cut_difference (ht : saturated r T) (hw : saturated r W) (n : Nat)
    (fix : forall j, j+1 = n -> forall z, homologyMap Rat j (onPatch (ht.inf hw)) z = z)
    (a : RelativeHomology Rat (cutPair T W) n) :
    Exists fun y : OpenGroup n T => (relativeHomologyProjection Rat (cutPair T W) n).hom y =
      a - relativeHomologyMap Rat n
        (actPair (show Min.min T W <= T from inf_le_left) (ht.inf hw) ht) a := by
  cases n with
  | zero => exact project_zero_onto (cutPair T W) _
  | succ n =>
    let f := actPair (show Min.min T W <= T from inf_le_left) (ht.inf hw) ht
    apply (downMap_zero (cutPair T W) n _).mp
    erw [map_sub, <- downMap_natural f]
    exact sub_eq_zero.mpr (fix n rfl _).symm

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1400000 in
/-- A fixed boundary on the actual overlap makes the difference of
a class and its retract split into classes on the two opens. -/
theorem split_retraction (ht : saturated r T) (hw : saturated r W)
    (hr : saturated r R) (cover : R <= Max.max T W) (i : W <= R) (j : T <= R)
    (n : Nat)
    (fix : forall l, l+1 = n -> forall z, homologyMap Rat l (onPatch (ht.inf hw)) z = z)
    (d : OpenGroup n R) :
    Exists fun a : OpenGroup n T => Exists fun b : OpenGroup n W =>
      d - homologyMap Rat n (onPatch hr) d =
        openHomologyMap n j a + openHomologyMap n i b := by
  let P := cutPair T W
  let Q := nestedPair i
  let g := cutMap i j
  let f := actPair (show Min.min T W <= T from inf_le_left) (ht.inf hw) ht
  let k := actPair i hw hr
  have comm : CategoryStruct.comp f g = CategoryStruct.comp g k := rfl
  let L := (relativeHomologyProjection Rat Q n).hom
  refine Exists.elim (project_cut i j cover n d) fun w h => ?_
  have self : openHomologyMap n (cover.trans (sup_le j i)) d = d := by
    change homologyMap Rat n ((Opens.toTopCat Y).map (CategoryStruct.id R)) d = d
    rw [CategoryTheory.Functor.map_id, homologyMap_id]
    rfl
  rw [self] at h
  have a0 : relativeHomologyMap Rat n g w = L d := h
  have eq : relativeHomologyMap Rat n g (relativeHomologyMap Rat n f w) =
      L (homologyMap Rat n (onPatch hr) d) := by
    rw [<- LinearMap.comp_apply, <- relativeHomologyMap_comp, comm, relativeHomologyMap_comp,
      LinearMap.comp_apply, a0]
    exact project_relative_map k n d
  refine Exists.elim (cut_difference ht hw n fix w) fun a ha => ?_
  have kill : L (d - homologyMap Rat n (onPatch hr) d - openHomologyMap n j a) = 0 := by
    have push : relativeHomologyMap Rat n g
        ((relativeHomologyProjection Rat P n).hom a) = L (openHomologyMap n j a) :=
      project_relative_map g n a
    erw [map_sub, map_sub, <- push, ha, map_sub, a0, eq, sub_self]
  refine Exists.elim ((relativeProjection_eq_zero_iff Q n _).mp kill) fun b hb =>
    Exists.intro a (Exists.intro b ?_)
  have back : openHomologyMap n i b =
      d - homologyMap Rat n (onPatch hr) d - openHomologyMap n j a := hb
  rw [back, add_comm, sub_add_cancel]

end
end LegendreTensor.Hodge
