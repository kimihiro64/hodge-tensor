/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CutRetraction

/-!
# Local determination of the difference from a retraction
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

private theorem emptyTrivial (Z : TopCat.{0}) [IsEmpty Z] (n : Nat) :
    Subsingleton (Homology Rat Z n) := by
  have hz : Limits.IsZero (SingularChainComplex Rat Z) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro i
    apply SSet.chainComplex_hom_ext
    intro s
    exact isEmptyElim ((Z.toSSetObjEquiv _) s Convexity.StdSimplex.barycenter)
  have h : Limits.IsZero (Homology Rat Z n) :=
    (HomologicalComplex.homologyFunctor _ _ n).map_isZero hz
  exact ModuleCat.isZero_iff_subsingleton.mp h

variable {Y : TopCat.{0}} {r : Quiver.Hom Y Y}
    {D : Type} [AddCommGroup D] [Module Rat D]

private theorem empty_sat (r : Quiver.Hom Y Y) : saturated r Bot.bot :=
  fun _ => Iff.rfl

private theorem patch_sat {I : Type} (V : I -> Opens Y)
    (sat : forall i, saturated r (V i)) (s : Finset I) :
    saturated r (addPatches Bot.bot V s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [addPatches] using empty_sat r
  | @insert i s _ ih =>
    have eq : addPatches Bot.bot V (insert i s) = Max.max (V i) (addPatches Bot.bot V s) := by
      unfold addPatches
      rw [Finset.sup_insert, sup_left_comm]
    rw [eq]
    exact (sat i).sup ih

set_option maxHeartbeats 1500000 in
/-- The target of the measurement can be any rational vector space.
Vanishing on the retract and on saturated patches suffices if their
intersections have no lower-degree defect. -/
theorem assemble_zero {R : Opens Y} (hr : saturated r R) (n : Nat)
    (F : LinearMap (RingHom.id Rat) (OpenGroup n R) D)
    (kill : forall d, F (homologyMap Rat n (onPatch hr) d) = 0)
    (lower : forall l, l+1 = n -> forall W : Opens Y, W <= R -> forall hw : saturated r W,
      forall z, homologyMap Rat l (onPatch hw) z = z)
    (small : forall t, Membership.mem R t ->
      Exists fun T : Opens Y => Exists fun i : T <= R =>
        saturated r T /\ Membership.mem T t /\ forall y, F (openHomologyMap n i y) = 0)
    (x : OpenGroup n R) : F x = 0 := by
  classical
  let I := Subtype (fun T : Opens Y => Exists fun i : T <= R =>
    saturated r T /\ forall y, F (openHomologyMap n i y) = 0)
  let V : I -> Opens Y := fun j => j.val
  have hv (j : I) : V j <= R := j.property.choose
  have ht (j : I) : saturated r (V j) := j.property.choose_spec.1
  have cover (t) (h : Membership.mem R t) : Membership.mem (Bot.bot : Opens Y) t \/
      Exists fun j => Membership.mem (V j) t := by
    refine Exists.elim (small t h) fun T hT => Exists.elim hT fun i hi => ?_
    let j : I := Subtype.mk T (Exists.intro i (And.intro hi.1 hi.2.2))
    exact Or.inr (Exists.intro j hi.2.1)
  refine Exists.elim (finite_open_carrier bot_le hv cover n x) fun s hs =>
    Exists.elim hs fun y hy => ?_
  rw [<- hy]
  clear hy hs x
  induction s using Finset.induction_on with
  | empty =>
    have le : addPatches Bot.bot V EmptyCollection.emptyCollection <= Bot.bot := by
      simp [addPatches]
    let T := (Opens.toTopCat Y).obj (addPatches Bot.bot V EmptyCollection.emptyCollection)
    have empty : IsEmpty T := IsEmpty.mk (fun t => le t.property)
    rw [(emptyTrivial T n).elim y 0, map_zero, map_zero]
  | @insert j s _ ih =>
    let W := addPatches Bot.bot V s
    let B := addPatches Bot.bot V (insert j s)
    have w : W <= R := patches_le bot_le hv s
    have b : B <= R := patches_le bot_le hv (insert j s)
    have eq : B = Max.max (V j) W := by
      unfold B W addPatches
      rw [Finset.sup_insert, sup_left_comm]
    have i : W <= B := le_sup_right.trans eq.ge
    have u : V j <= B := le_sup_left.trans eq.ge
    have hB : saturated r B := patch_sat V ht _
    refine Exists.elim (split_retraction (ht j) (patch_sat V ht s) hB eq.le i u n
      (fun l hl => lower l hl _ (inf_le_left.trans (hv j)) _) y) fun a ha =>
      Exists.elim ha fun c hc => ?_
    have z := congrArg (fun d => F (openHomologyMap n b d)) hc
    change F (openHomologyMap n b (y - homologyMap Rat n (onPatch hB) y)) =
      F (openHomologyMap n b (openHomologyMap n u a + openHomologyMap n i c)) at z
    rw [map_sub, patch_natural n hB hr b, map_sub, kill, sub_zero,
      map_add, map_add] at z
    have left : F (openHomologyMap n b (openHomologyMap n u a)) = 0 :=
      (congrArg F (DFunLike.congr_fun (openHomologyMap_comp n u b) a).symm).trans
        (j.property.choose_spec.2 a)
    have right : F (openHomologyMap n b (openHomologyMap n i c)) = 0 :=
      (congrArg F (DFunLike.congr_fun (openHomologyMap_comp n i b) c).symm).trans (ih c)
    rw [left, right, zero_add] at z
    exact z

/-- Each point admits arbitrarily small saturated patches on which
the retraction preserves homology below the threshold. -/
def fixedLocally (r : Quiver.Hom Y Y) (k : Nat) : Prop :=
  forall R : Opens Y, saturated r R -> forall t, Membership.mem R t ->
    Exists fun T : Opens Y => T <= R /\ Membership.mem T t /\ Exists fun h : saturated r T =>
      forall l, l < k -> forall z, homologyMap Rat l (onPatch h) z = z

set_option maxHeartbeats 1000000 in
theorem fixedLocally.everywhere (k : Nat) (good : fixedLocally r k)
    (idem : forall y : Y, r (r y) = r y)
    (n : Nat) (hn : n < k) (R : Opens Y) (hr : saturated r R) (x : OpenGroup n R) :
    homologyMap Rat n (onPatch hr) x = x := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    let f := homologyMap Rat n (onPatch hr)
    let F : LinearMap (RingHom.id Rat) (OpenGroup n R) (OpenGroup n R) := f - LinearMap.id
    have kill (d) : F (f d) = 0 := by
      have eq : CategoryStruct.comp (onPatch hr) (onPatch hr) = onPatch hr :=
        TopCat.ext (fun t => Subtype.ext (idem t.val))
      have rep := congrArg (homologyMap Rat n) eq
      rw [homologyMap_comp] at rep
      exact sub_eq_zero.mpr (DFunLike.congr_fun rep d)
    apply sub_eq_zero.mp
    refine assemble_zero hr n F kill ?_ ?_ x
    next =>
      intro l hl W _ hw
      exact ih l (by omega) (by omega) W hw
    next =>
      intro t ht
      refine Exists.elim (good R hr t ht) fun T hT => Exists.elim hT.2.2 fun h he =>
        Exists.intro T (Exists.intro hT.1 (And.intro h (And.intro hT.2.1 ?_)))
      intro y
      apply sub_eq_zero.mpr
      exact (patch_natural n h hr hT.1 y).symm.trans
        (congrArg (openHomologyMap n hT.1) (he n hn y))

end
end LegendreTensor.Hodge
