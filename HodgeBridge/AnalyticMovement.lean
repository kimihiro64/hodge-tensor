/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import DenseOverlap

/-!
# Moving inside an analytic open by local relative vanishing
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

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

/-- Every point to be removed has a basis of neighborhoods with
the required relative homology vanishing range. -/
def localRange (J D : Opens Y) (b : Nat) : Prop :=
  forall R : Opens Y, R <= J -> forall y, Membership.mem R y ->
    Not (Membership.mem D y) -> Exists fun T : Opens Y =>
      T <= R /\ Membership.mem T y /\
      forall n, n < b -> Subsingleton (RelativeHomology Rat (cutPair T D) n)

private theorem absolute_onto (V W : Opens Y) (n : Nat)
    (zero : Subsingleton (RelativeHomology Rat (cutPair V W) n)) :
    Function.Surjective (openHomologyMap n (show Min.min V W <= V from inf_le_left)) := by
  intro a
  exact (relativeProjection_eq_zero_iff (cutPair V W) n a).mp (zero.elim _ _)

private theorem pass_to_earlier (T W : Opens Y) (n : Nat)
    (zero : forall a : RelativeHomology Rat (cutPair T W) n, a = 0) :
    Function.Surjective (openHomologyMap n (show W <= Max.max T W from le_sup_right)) := by
  intro d
  let i : W <= Max.max T W := le_sup_right
  let j : T <= Max.max T W := le_sup_left
  refine Exists.elim (project_cut i j le_rfl n d) fun a ha => ?_
  have eq : openHomologyMap n (le_rfl.trans (sup_le j i)) d = d :=
    (DFunLike.congr_fun (show openHomologyMap n (le_refl (Max.max T W)) = LinearMap.id by
      unfold openHomologyMap homologyMap
      rw [show homOfLE (le_refl (Max.max T W)) = CategoryStruct.id _ from rfl,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]) d)
  rw [eq, zero a, map_zero] at ha
  exact (relativeProjection_eq_zero_iff (nestedPair i) n d).mp ha.symm

set_option maxHeartbeats 1200000 in
private theorem enlarged_zero (T W D : Opens Y) (n : Nat)
    (inside : Min.min T D <= W)
    (zero : Subsingleton (RelativeHomology Rat (cutPair T D) n))
    (prev : forall j, j + 1 = n ->
      Function.Surjective (openHomologyMap j
        (show Min.min T D <= Min.min T W from le_inf inf_le_left inside))) :
    forall a : RelativeHomology Rat (cutPair T W) n, a = 0 := by
  let P := cutPair T W
  let i : Min.min T D <= Min.min T W := le_inf inf_le_left inside
  let j : Min.min T W <= T := inf_le_left
  have onto : Function.Surjective (relativeHomologyProjection Rat P n).hom := by
    cases n with
    | zero => exact project_zero_onto P
    | succ k =>
      intro a
      apply (downMap_zero P k a).mp
      let c : OpenGroup k (Min.min T W) := downMap P k a
      have die : openHomologyMap k j c = 0 := downMap_killed P k a
      refine Exists.elim (prev k rfl c) fun w hw => ?_
      have kill : openHomologyMap k (i.trans j) w = 0 :=
        (DFunLike.congr_fun (openHomologyMap_comp k i j) w).trans
          ((congrArg (openHomologyMap k j) hw).trans die)
      have inj : Function.Injective (openHomologyMap k (i.trans j)) :=
        injective_of_relative_vanishing (cutPair T D) k zero
      have eq := inj (kill.trans (map_zero _).symm)
      exact hw.symm.trans ((congrArg (openHomologyMap k i) eq).trans (map_zero _))
  intro a
  refine Exists.elim (onto a) fun v hv => ?_
  refine Exists.elim (absolute_onto T D n zero v) fun u hu => ?_
  rw [<- hv]
  apply (relativeProjection_eq_zero_iff P n v).mpr
  exact Exists.intro (openHomologyMap n i u)
    ((DFunLike.congr_fun (openHomologyMap_comp n i j) u).symm.trans hu)

private theorem remove_patches {R U : Opens Y} {I : Type} (V : I -> Opens Y)
    (hu : U <= R) (hv : forall i, V i <= R) (n : Nat)
    (drop : forall i W, W <= R -> U <= W ->
      Function.Surjective (openHomologyMap n (show W <= Max.max (V i) W from le_sup_right)))
    (s : Finset I) (z : OpenGroup n (addPatches U V s)) :
    representedIn n U R (openHomologyMap n (patches_le hu hv s) z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have le : addPatches U V EmptyCollection.emptyCollection <= U := by simp [addPatches]
    exact Exists.intro hu (Exists.intro (openHomologyMap n le z)
      (DFunLike.congr_fun (openHomologyMap_comp n le hu) z).symm)
  | @insert i s hi ih =>
    let W := addPatches U V s
    have eq : addPatches U V (insert i s) = Max.max (V i) W := by
      unfold W addPatches
      rw [Finset.sup_insert, sup_left_comm]
    have le : W <= addPatches U V (insert i s) := le_sup_right.trans eq.ge
    have onto : Function.Surjective (openHomologyMap n le) := by
      suffices forall B, B = Max.max (V i) W -> forall k : W <= B,
          Function.Surjective (openHomologyMap n k) from this _ eq le
      intro B h k
      subst B
      exact drop i W (patches_le hu hv s) le_sup_left
    refine Exists.elim (onto z) fun w hw => ?_
    have compare : openHomologyMap n (patches_le hu hv s) w =
        openHomologyMap n (patches_le hu hv (insert i s)) z :=
      (DFunLike.congr_fun (openHomologyMap_comp n le (patches_le hu hv (insert i s))) w).trans
        (congrArg (openHomologyMap n (patches_le hu hv (insert i s))) hw)
    rw [<- compare]
    exact ih w

set_option maxHeartbeats 1300000 in
/-- Local vanishing up to the threshold gives global surjectivity on
every subopen. The induction descends in degree on the actual overlap. -/
theorem localRange.move {J D : Opens Y} {b : Nat} (good : localRange J D b)
    (n : Nat) (hn : n < b) (R : Opens Y) (sub : R <= J) (x : OpenGroup n R) :
    representedIn n (Min.min R D) R x := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    let U := Min.min R D
    let I := Subtype (fun T : Opens Y => T <= R /\
      forall j, j < b -> Subsingleton (RelativeHomology Rat (cutPair T D) j))
    let V : I -> Opens Y := fun i => i.val
    have hu : U <= R := inf_le_left
    have hv (i) : V i <= R := i.property.1
    have cover (y) (hy : Membership.mem R y) :
        Membership.mem U y \/ Exists fun i => Membership.mem (V i) y := by
      by_cases mem : Membership.mem D y
      next => exact Or.inl (And.intro hy mem)
      next =>
        refine Exists.elim (good R sub y hy mem) fun T ht => ?_
        exact Or.inr (Exists.intro (Subtype.mk T (And.intro ht.1 ht.2.2)) ht.2.1)
    refine Exists.elim (finite_open_carrier hu hv cover n x) fun s hs =>
      Exists.elim hs fun z hz => ?_
    rw [<- hz]
    refine remove_patches V hu hv n ?_ s z
    intro i W wr uw
    have inside : Min.min (V i) D <= W :=
      (inf_le_inf (hv i) le_rfl).trans uw
    apply pass_to_earlier (V i) W n
    apply enlarged_zero _ _ D _ inside (i.property.2 n hn)
    intro j hj y
    have le : Min.min (Min.min (V i) W) D <= Min.min (V i) D :=
      inf_le_inf inf_le_left le_rfl
    have small : j < n := by omega
    refine Exists.elim (ih j small (small.trans hn) _ ((inf_le_right.trans wr).trans sub) y)
      fun k hk => Exists.elim hk fun w hw => ?_
    let m := le_inf (show Min.min (V i) D <= V i from inf_le_left) inside
    exact Exists.intro (openHomologyMap j le w)
      ((DFunLike.congr_fun (openHomologyMap_comp j le m) w).symm.trans hw)

end
end LegendreTensor.Hodge
