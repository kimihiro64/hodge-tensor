/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CommonCarrier

/-!
# Simultaneous lifts through every later deletion
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (A : Closeds X.left) (z : X.left) (U V : PatchOpen X)

/-- True overlap boundaries of union classes. Restrict the relative
classes by the matching condition before taking their boundary. -/
def actualBoundaries (B R : PatchOpen X) :
    Submodule Rat (OpenGroup (2*p-1) (Min.min B R)) :=
  let i : R <= Max.max B R := le_sup_right
  let g := (relativeHomologyProjection Rat (nestedPair i) (2*p)).hom
  let j := relativeHomologyMap Rat (2*p) (cutMap i (show B <= Max.max B R from le_sup_left))
  Submodule.map (lowerBoundary (cutPair B R) p hp) (Submodule.comap j (LinearMap.range g))

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem actual_iff (B R : PatchOpen X) (w : OpenGroup (2*p-1) (Min.min B R)) :
    Membership.mem (actualBoundaries X p hp B R) w <->
      Exists fun d => matched p hp R B w d := by
  constructor
  next =>
    intro h
    refine Exists.elim h fun a ha => Exists.elim ha.1 fun d hd => ?_
    exact Exists.intro d (Exists.intro a (And.intro ha.2 hd.symm))
  next =>
    intro h
    refine Exists.elim h fun d hd => Exists.elim hd fun a ha => ?_
    exact Exists.intro a (And.intro (Exists.intro d ha.2.symm) ha.1)

def carriesDirections (B R : PatchOpen X) : Prop :=
  allCuts X p A z (Max.max U V) <=
    LinearMap.range (openHomologyMap (2*p) (show Max.max B R <= Top.top from le_top))

set_option maxHeartbeats 1400000 in
theorem carries_after_cuts (D F : Closeds X.left)
    (hd : stratumCut X z D) (hf : stratumCut X z F) (R : PatchOpen X)
    (inside : cutOpen X A (Max.max (cutOpen X A U D) (cutOpen X A V D)) F <=
      Max.max (cutOpen X A U D) R) :
    carriesDirections X p A z U V (cutOpen X A U D) R := by
  let B := cutOpen X A U D
  let J := Max.max D F
  have sub : cutOpen X A (Max.max U V) J <= Max.max B R := by
    intro y hy
    have small := outside_le X (sup_le_sup (le_refl A) (show D <= J from le_sup_left)) hy.2
    have more := outside_le X (sup_le_sup (le_refl A) (show F <= J from le_sup_right)) hy.2
    exact inside (And.intro (Or.elim hy.1 (fun h => Or.inl (And.intro h small))
      (fun h => Or.inr (And.intro h small))) more)
  intro b hb
  refine Exists.elim (allCuts_le X p A z (Max.max U V) (cut_join X z hd hf) hb)
    fun d hd => Exists.intro (openHomologyMap (2*p) sub d) ?_
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) sub le_top) d).symm.trans hd

variable (M : overlapProjection X p A z U V)
    (B R : PatchOpen X) (u : B <= U) (v : R <= V)

/-- The lifts are matched classes for the smaller union, even though
their common measurement is fixed on the original overlap. -/
def simultaneousLift (H : PatchOpen X) (i : H <= Min.min B R)
    (T : directionLift X p A z U V (2*p-1) H) : Prop :=
  forall x,
    (Exists fun d => matched p hp R B (openHomologyMap (2*p-1) i (T x)) d) /\
    M (openHomologyMap (2*p-1) (i.trans (inf_le_inf u v)) (T x)) = x

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5200 in
theorem persistent_carrier (P : ambientProjection X p A z U V)
    (proj : projectsDirections X p A z U V P) (read : readsDirections X p hp A z U V P M)
    (carry : carriesDirections X p A z U V B R)
    (H0 : PatchOpen X) (inside : closure (H0 : Set (ComplexPoint X)) <=
      ((Min.min B R : PatchOpen X) : Set (ComplexPoint X))) :
    Exists fun H : PatchOpen X => H0 <= H /\
      IsCompact (closure (H : Set (ComplexPoint X))) /\
      closure (H : Set (ComplexPoint X)) <= ((Min.min B R : PatchOpen X) : Set (ComplexPoint X)) /\
      Exists fun i : H <= Min.min B R => Exists fun T =>
        simultaneousLift X p hp A z U V M B R u v H i T := by
  classical
  let K := actualBoundaries X p hp B R
  let j := openHomologyMap (2*p-1) (inf_le_inf u v)
  let f := M.comp (j.comp K.subtype)
  have onto : Function.Surjective f := by
    intro x
    refine Exists.elim x.property fun b hb => Exists.elim (carry hb.1) fun d hd =>
      Exists.elim (match_from_union p hp R B d) fun w hw => ?_
    have mem : Membership.mem K w := (actual_iff X p hp B R w).mpr (Exists.intro d hw)
    refine Exists.intro (Subtype.mk w mem) ?_
    change M (j w) = x
    have eq := read_smaller X p hp A z U V P M read B R u v w d hw
    refine eq.trans ((congrArg P hd).trans ?_)
    exact Subtype.ext ((proj.2 b hb.1).trans hb.2)
  refine Exists.elim (f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto))
    fun a ha => Exists.elim (common_carrier X p A z U V (Min.min B R) H0 inside
      (2*p-1) (K.subtype.comp a)) fun H h => Exists.elim h.2.2.2 fun i hi =>
    Exists.elim hi fun T ht => Exists.intro H (And.intro h.1 (And.intro h.2.1
      (And.intro h.2.2.1 (Exists.intro i (Exists.intro T ?_)))))
  intro x
  have same : openHomologyMap (2*p-1) i (T x) = (a x).val := DFunLike.congr_fun ht x
  refine And.intro ((actual_iff X p hp B R _).mp ?_) ?_
  next =>
    rw [same]
    exact (a x).property
  next =>
    rw [openHomologyMap_comp (2*p-1) i (inf_le_inf u v), LinearMap.comp_apply, same]
    exact DFunLike.congr_fun ha x

end
end LegendreTensor.Hodge
