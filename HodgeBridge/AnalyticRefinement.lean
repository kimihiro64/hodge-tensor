/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import AnalyticMovement

/-!
# Preserving a prescribed analytic lift under a proper algebraic cut
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

private theorem pure_cut {Y : TopCat.{0}} (S : Closeds Y) (T : Opens Y)
    (n : Nat) (zero : IsZero (ModuleCat.of Rat (RelativeCohomology Rat
      (neighborhoodSupportComplementPair (T : Set Y) (S : Set Y)) n))) :
    Subsingleton (RelativeHomology Rat (cutPair T S.compl) n) := by
  let e := ((HomologicalComplex.homologyFunctor (ModuleCat Rat) (ComplexShape.up Nat) n).mapIso
    (HomologicalComplex.linearDualIso ((relativeChainFunctor Rat).mapIso
      (openIntersectionPairIsoSupportComplement Y (S : Set Y) S.isClosed T).symm))).toLinearEquiv
  have sub : Subsingleton (RelativeCohomology Rat
      (neighborhoodSupportComplementPair (T : Set Y) (S : Set Y)) n) :=
    ModuleCat.isZero_iff_subsingleton.mp zero
  have ss : Subsingleton (RelativeCohomology Rat (cutPair T S.compl) n) := by
    constructor
    intro a b
    exact e.injective (sub.elim _ _)
  constructor
  intro a b
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff Rat _).mp
  intro f
  refine Exists.elim ((relativeCohomologyEquivDualHomology Rat (cutPair T S.compl) n).surjective f)
    fun c hc => ?_
  rw [<- hc, ss.elim c 0, map_zero]
  rfl

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

private theorem smooth_range (x : X.left) {m : Nat} (depth : Order.coheight x = m) :
    localRange (Y := TopCat.of (ComplexPoint X))
      (outside X (cycleComponentSingularAmbientClosedFiltration X x 0))
      (cycleComponentAnalyticClosedSupport X x).compl (2*m) := by
  intro R sub y mem on
  have smooth : Membership.mem (cycleComponentSmoothSupportAmbientOpen X x) y :=
    fun bad => (sub mem).2 bad
  have hit : Membership.mem (cycleComponentSupport X x) y :=
    Classical.byContradiction (fun no => on no)
  refine Exists.elim (cycleComponentSmoothSupport_exists_relativeCohomology_vanishing
    X x depth y hit smooth R mem) fun W hw =>
      Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro n hn
  exact pure_cut (Y := TopCat.of (ComplexPoint X))
    (cycleComponentAnalyticClosedSupport X x) W n (hw.2.2 _ hn.ne)

private def canRemove (Z : Closeds X.left) (n : Nat) : Prop :=
  forall (R : Opens (TopCat.of (ComplexPoint X))) (u : OpenGroup n R),
    representedIn n (Min.min R (outside X Z)) R u

private theorem combine {A B : Closeds X.left} {n : Nat}
    (left : canRemove X A n) (right : canRemove X B n) :
    canRemove X (Max.max A B) n := by
  intro R u
  refine Exists.elim (left R u) fun i hi => Exists.elim hi fun v hv =>
    Exists.elim (right _ v) fun j hj => Exists.elim hj fun w hw => ?_
  have k : Min.min (Min.min R (outside X A)) (outside X B) <=
      Min.min R (outside X (Max.max A B)) := by
    intro y hy
    exact And.intro hy.1.1 (And.intro trivial (fun hit => Or.elim hit hy.1.2.2 hy.2.2))
  have out : Min.min R (outside X (Max.max A B)) <= R := inf_le_left
  refine Exists.intro out (Exists.intro (openHomologyMap n k w) ?_)
  exact (DFunLike.congr_fun (openHomologyMap_comp n k out) w).symm.trans
    ((DFunLike.congr_fun (openHomologyMap_comp n j i) w).trans
      ((congrArg (openHomologyMap n i) hw).trans hv))

omit [IsProjective X.hom] in
private theorem finite_depth (x : X.left) :
    Exists fun m : Nat => Order.coheight x = m := by
  refine Exists.elim (Smooth.exists_smoothOfRelativeDimension X.hom) fun d hd => ?_
  have h := SmoothOfRelativeDimension.coheight_le_complex (f := X.hom) (d := d) x
  have fin : Not (Order.coheight x = Top.top) :=
    ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top d)))
  exact Exists.intro _ (ENat.natCast_toNat fin).symm

local macro "rangeComponent" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry "range_cycleComponent\u03b9")

set_option maxHeartbeats 1200000 in
private theorem remove_component (Z : Closeds X.left) (x : X.left)
    (gen : IsGenericPoint x (Z : Set X.left)) (b n : Nat)
    (depth : (b : ENat) <= Order.coheight x) (small : n < 2*b)
    (ih : forall D : Closeds X.left, D < Z -> codimAtLeast X b D -> canRemove X D n) :
    canRemove X Z n := by
  let S := cycleComponentSingularAmbientClosedFiltration X x 0
  have lt : S < Z := by
    apply lt_of_le_not_ge
    next =>
      intro y hy
      change Membership.mem (Z : Set X.left) y
      rw [<- gen.def, <- rangeComponent X.left x]
      exact Exists.elim hy fun t ht => Exists.intro t ht.2
    next => exact fun le => generic_not_singular X x (le gen.mem)
  refine Exists.elim (finite_depth X x) fun m hm => ?_
  have le : b <= m := ENat.natCast_le_natCast.mp (depth.trans hm.le)
  have high : codimAtLeast X b S := fun y h =>
    (ENat.natCast_le_natCast.mpr (le.trans (Nat.le_succ m))).trans
      (singular_depth X m x hm y h)
  intro R u
  refine Exists.elim (ih S lt high R u) fun i hi => Exists.elim hi fun v hv =>
    Exists.elim ((smooth_range X x hm).move n (by omega) _ inf_le_right v)
      fun j hj => Exists.elim hj fun w hw => ?_
  have k : Min.min (Min.min R (outside X S)) (cycleComponentAnalyticClosedSupport X x).compl <=
      Min.min R (outside X Z) := by
    intro y hy
    refine And.intro hy.1.1 (And.intro trivial (fun hit => hy.2 ?_))
    change Membership.mem (closure ({x} : Set X.left)) (Point.underlying (X := X) y)
    rw [gen.def]
    exact hit
  have out : Min.min R (outside X Z) <= R := inf_le_left
  refine Exists.intro out (Exists.intro (openHomologyMap n k w) ?_)
  exact (DFunLike.congr_fun (openHomologyMap_comp n k out) w).symm.trans
    ((DFunLike.congr_fun (openHomologyMap_comp n j i) w).trans
      ((congrArg (openHomologyMap n i) hw).trans hv))

set_option maxHeartbeats 1200000 in
/-- Every class below the real codimension can be represented off Z
inside its original analytic open, including near the singular locus. -/
theorem analytic_move (Z : Closeds X.left) (b : Nat) (depth : codimAtLeast X b Z)
    (n : Nat) (small : n < 2*b) (R : Opens (TopCat.of (ComplexPoint X))) (u : OpenGroup n R) :
    representedIn n (Min.min R (outside X Z)) R u := by
  classical
  let := isNoetherian_of_isProjective X
  suffices all : forall D : Closeds X.left, codimAtLeast X b D -> canRemove X D n from
    all Z depth R u
  intro D
  apply wellFounded_lt.induction D
  intro E ih he
  refine Exists.elim (NoetherianSpace.exists_finset_irreducible E) fun S hS => ?_
  have build (s : Finset (Closeds X.left)) (le : s.sup id <= E)
      (irr : forall A, Membership.mem s A -> IsIrreducible (A : Set X.left)) :
      canRemove X (s.sup id) n := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      intro T t
      have eq : Min.min T (outside X Bot.bot) = T := by
        apply inf_eq_left.mpr
        exact fun _ _ => And.intro trivial (fun h => False.elim h)
      rw [eq]
      exact representedIn_self _ _ _
    | @insert A s _ ind =>
      rw [Finset.sup_insert, id_eq] at le
      rw [Finset.sup_insert, id_eq]
      have al : A <= E := (le_sup_left : A <= Max.max A (s.sup id)).trans le
      have bl : s.sup id <= E := le_sup_right.trans le
      have ir := irr A (Finset.mem_insert_self _ _)
      let x := ir.genericPoint
      have hx : IsGenericPoint x (A : Set X.left) := ir.isGenericPoint_genericPoint A.isClosed
      exact combine X (remove_component X A x hx b n (he x (al hx.mem)) small
        (fun F lt => ih F (lt_of_lt_of_le lt al)))
        (ind bl (fun _ h => irr _ (Finset.mem_insert_of_mem h)))
  have result := build S hS.2.ge (fun a ha => hS.1 (Subtype.mk a ha))
  rw [hS.2]
  exact result

/-- The omitted set can be an arbitrary part of the deep algebraic set.
No algebraicity of the complement of R is required. -/
theorem analytic_injective (Z : Closeds X.left) (b : Nat) (depth : codimAtLeast X b Z)
    (n : Nat) (small : n+1 < 2*b) (R : Opens (TopCat.of (ComplexPoint X)))
    (inc : outside X Z <= R) :
    Function.Injective (openHomologyMap n (show R <= Top.top from le_top)) := by
  intro x y eq
  apply sub_eq_zero.mp
  let i : R <= Top.top := le_top
  have zero : openHomologyMap n i (x-y) = 0 := by rw [map_sub, eq, sub_self]
  have move := analytic_move X Z b depth n (by omega) R (x-y)
  rw [inf_eq_right.mpr inc] at move
  refine Exists.elim move fun j hj => Exists.elim hj fun w hw => ?_
  have died : openHomologyMap n (show outside X Z <= Top.top from le_top) w = 0 :=
    (DFunLike.congr_fun (openHomologyMap_comp n j i) w).trans
      ((congrArg (openHomologyMap n i) hw).trans zero)
  have w0 := (outside_homology_range X Z b depth).2 n small (died.trans (map_zero _).symm)
  exact hw.symm.trans ((congrArg (openHomologyMap n j) w0).trans (map_zero _))

set_option maxHeartbeats 900000 in
/-- If Z meets the algebraic complement of the guaranteed open in
codimension at least p+1, avoidance on X keeps this exact lift on R. -/
theorem analytic_refine (p : Nat) (R : Opens (TopCat.of (ComplexPoint X)))
    (A Z : Closeds X.left) (reach : outside X A <= R)
    (deep : codimAtLeast X (p+1) (Min.min A Z)) (u : OpenGroup (2*p) R)
    (avoid : representedIn (2*p) (outside X Z) Top.top
      (openHomologyMap (2*p) (show R <= Top.top from le_top) u)) :
    representedIn (2*p) (Min.min R (outside X Z)) R u := by
  let i : R <= Max.max R (outside X Z) := le_sup_left
  let j : outside X Z <= Max.max R (outside X Z) := le_sup_right
  have sub : outside X (Min.min A Z) <= Max.max R (outside X Z) := by
    intro y hy
    by_cases h : Membership.mem (outside X Z) y
    next => exact Or.inr h
    next =>
      apply Or.inl
      apply reach
      exact And.intro trivial (fun a => h (And.intro trivial (fun b => hy.2 (And.intro a b))))
  refine Exists.elim avoid fun k hk => Exists.elim hk fun v hv => ?_
  have agree : openHomologyMap (2*p) i u = openHomologyMap (2*p) j v := by
    have inj := analytic_injective X _ _ deep (2*p) (by omega) _ sub
    let l : Max.max R (outside X Z) <= Top.top := le_top
    apply inj
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i l) u).symm.trans
      (hv.symm.trans (DFunLike.congr_fun (openHomologyMap_comp (2*p) j l) v))
  refine Exists.elim (common_open_lift (2*p) _ _ u v agree) fun w hw =>
    Exists.intro inf_le_left (Exists.intro w hw.1)

end
end LegendreTensor.Hodge
