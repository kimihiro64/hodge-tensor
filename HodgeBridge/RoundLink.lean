/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FiberSlices

/-!
# Two projections detect the first possible normal degree
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (B S : TopCat.{0})

private theorem slices_agree [PathConnectedSpace B] (b c : B) (n : Nat) :
    homologyMap Rat n (sliceAtPoint B S b) = homologyMap Rat n (sliceAtPoint B S c) := by
  let path := PathConnectedSpace.somePath b c
  let g : Prod unitInterval S -> Prod B S := fun x => (path x.1, x.2)
  have cont : Continuous g := (path.continuous.comp continuous_fst).prodMk continuous_snd
  have ht : Nonempty (TopCat.Homotopy (sliceAtPoint B S b) (sliceAtPoint B S c)) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk g cont) ?_ ?_)
    next => intro z; exact Prod.ext path.source rfl
    next => intro z; exact Prod.ext path.target rfl
  exact congrArg ModuleCat.Hom.hom
    (ht.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)

private theorem kernel_of_factor {X Y Z : TopCat.{0}} (n : Nat)
    (f : Quiver.Hom X Y) (g : Quiver.Hom Y Z) (x : Homology Rat X n)
    (zero : homologyMap Rat n f x = 0) :
    homologyMap Rat n (CategoryStruct.comp f g) x = 0 := by
  rw [homologyMap_comp, LinearMap.comp_apply, zero, map_zero]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- No mixed term can occur in this degree. The base need only have
a contractible open basis and be path connected. -/
theorem joint_slices [PathConnectedSpace B] [PathConnectedSpace S]
    (basis : hasPatchBasis B) (k : Nat)
    (van : forall n, 0 < n -> n < k -> Subsingleton (Homology Rat S n))
    (x : Homology Rat (sliceProduct B S) k)
    (one : homologyMap Rat k (baseMap B S) x = 0)
    (two : homologyMap Rat k (normalMap B S) x = 0) : x = 0 := by
  let Y := sliceProduct B S
  let b : B := Classical.choice inferInstance
  let s : S := Classical.choice inferInstance
  let r := retractAt B S s
  let t := CategoryStruct.comp (normalMap B S) (sliceAtPoint B S b)
  let R := homologyMap Rat k r
  let T := homologyMap Rat k t
  let F : LinearMap (RingHom.id Rat) (Homology Rat Y k) (Homology Rat Y k) :=
    LinearMap.id - T
  let G : LinearMap (RingHom.id Rat) (Homology Rat Y k) (Homology Rat Y k) :=
    F.comp (LinearMap.id - R)
  have bottom (y) : G (R y) = 0 := by
    have eq : CategoryStruct.comp r r = r := rfl
    have act := homologyMap_comp Rat k r r
    rw [eq] at act
    have fix : R (R y) = R y := DFunLike.congr_fun act.symm y
    change F (R y - R (R y)) = 0
    rw [fix, sub_self, map_zero]
  have side (c : B) (z : Homology Rat S k) : F (homologyMap Rat k (sliceAtPoint B S c) z) = 0 := by
    have eq : CategoryStruct.comp (sliceAtPoint B S c) t = sliceAtPoint B S b := rfl
    have act := homologyMap_comp Rat k (sliceAtPoint B S c) t
    rw [eq, slices_agree B S b c k] at act
    exact sub_eq_zero.mpr (DFunLike.congr_fun act z)
  have both (c : B) (z : Homology Rat S k) :
      G (homologyMap Rat k (sliceAtPoint B S c) z) = 0 := by
    let j := sliceAtPoint B S c
    let f : Quiver.Hom S S := TopCat.ofHom (ContinuousMap.const S s)
    have eq : CategoryStruct.comp j r = CategoryStruct.comp f j := rfl
    have act := congrArg (homologyMap Rat k) eq
    rw [homologyMap_comp, homologyMap_comp] at act
    change F (homologyMap Rat k j z - R (homologyMap Rat k j z)) = 0
    have same : R (homologyMap Rat k j z) = homologyMap Rat k j (homologyMap Rat k f z) :=
      DFunLike.congr_fun act z
    rw [map_sub, same, side, side, sub_zero]
  let i : Quiver.Hom B Y := TopCat.ofHom
    (ContinuousMap.mk (fun a => (a, s)) (continuous_id.prodMk continuous_const))
  have left : R x = 0 := kernel_of_factor k (baseMap B S) i x one
  have right : T x = 0 := kernel_of_factor k (normalMap B S) (sliceAtPoint B S b) x two
  have zero := test_slices B S basis s k van G bottom both x
  change x - R x - T (x - R x) = 0 at zero
  rwa [left, sub_zero, right, sub_zero] at zero

private def real_link (p : Nat) : Homeomorph (LinkSpace p) (puncturedPair Real (p*2)).snd := by
  apply (complexRealHomeomorph p).subtype
  intro z
  exact not_congr (Complex.piCoordCLE p).map_eq_zero_iff.symm

private theorem link_low (p : Nat) (n : Nat) (pos : 0 < n) (lt : n < 2*p-1) :
    Subsingleton (Homology Rat (LinkSpace p) n) := by
  let j := TopCat.isoOfHomeo (X := LinkSpace p) (Y := (puncturedPair Real (p*2)).snd)
    (real_link p)
  let iso := Functor.mapIso ((singularHomologyFunctor.{0,0,1} (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat)) j
  have h := standardPuncturedHomology_isZero_of_lt (p*2) n pos.ne' (by omega)
  exact ModuleCat.isZero_iff_subsingleton.mp (h.of_iso iso)

theorem joint_normal [PathConnectedSpace B] (basis : hasPatchBasis B)
    (p : Nat) (hp : 0 < p) (x : Homology Rat (sliceProduct B (LinkSpace p)) (2*p-1))
    (one : homologyMap Rat (2*p-1) (baseMap B (LinkSpace p)) x = 0)
    (two : homologyMap Rat (2*p-1) (normalMap B (LinkSpace p)) x = 0) : x = 0 := by
  have path := puncturedPair_pathConnectedSpace (p*2) (by omega)
  have link : PathConnectedSpace (LinkSpace p) := (real_link p).symm.pathConnectedSpace
  exact joint_slices B (LinkSpace p) basis _ (link_low p) x one two

end
end LegendreTensor.Hodge
