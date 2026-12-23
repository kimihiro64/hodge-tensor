/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CompactLink

/-!
# A common compact boundary with all chart readings zero
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (A : Closeds X.left) (z : X.left)
    (b : PeriodDomain X p) (B C R : PatchOpen X) (le : R <= C)
    (r : OddReturn X p) (g j : OnMeeting X B C (OddForms X p))
    (L : AddMonoidHom (EvenReading X p (Max.max B C)) Rat)

def readTerm (g : OnMeeting X B C (OddForms X p)) :=
  oddPeriod X p hp B C (CategoryStruct.comp g r)

/-- The lift and its calibration are fixed for the two terms together.
All chart maps may depend on the compactly carried boundary. -/
def compactTerms : Prop :=
  Exists fun H : PatchOpen X =>
    IsCompact (closure (H : Set (ComplexPoint X))) /\
    closure (H : Set (ComplexPoint X)) <= ((Min.min B R : PatchOpen X) : Set (ComplexPoint X)) /\
    Exists fun i : H <= Min.min B R => Exists fun w : OpenGroup (2*p-1) H =>
      let u := openHomologyMap (2*p-1) (i.trans (inf_le_inf le_rfl le)) w
      linkLift X p hp C B b u /\ Not (u = 0) /\
      readTerm X p hp B C r g u = returnedValue X p B C L r g /\
      readTerm X p hp B C r j u = returnedValue X p B C L r j /\
      readTerm X p hp B C r g u + readTerm X p hp B C r j u = 1 /\
      forall f : patchLink X p R,
        let h := pullLink X p H R (i.trans inf_le_right) f
        homologyMap Rat (2*p-1) h w = 0 /\
        forall a : patchLink X p H, Not (homologyMap Rat (2*p-1) a w = 0) ->
          extremeError X p H a h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
/-- The singular value is normalized on the true derived boundary
at every smaller open. -/
theorem readTerm_cut (F : Closeds X.left)
    (d : OpenGroup (2*p) (cutOpen X A (Max.max B C) F))
    (u : OpenGroup (2*p-1) (Min.min B C))
    (hit : matched p hp C B u (cutInside X p A (Max.max B C) F d)) :
    readTerm X p hp B C r g u =
      integrateArrow X p (cutOpen X A (Max.max B C) F)
        (CategoryStruct.comp (openIn X (cutInclusion X A (Max.max B C) F))
          (termBoundary X p B C r g)) d := by
  refine (oddPeriod_match X p hp B C (CategoryStruct.comp g r) u _ hit).trans ?_
  exact (integrateArrow_pull X p _ (cutInclusion X A (Max.max B C) F)
    (termBoundary X p B C r g) d).symm

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
theorem compact_terms (F : Closeds X.left)
    (inside : cutOpen X A (Max.max B C) F <= Max.max B R)
    (cal : calibrated X p A z (Max.max B C) b L)
    (data : realizedPair X p A z b B C r g j F) :
    compactTerms X p hp b B C R le r g j L := by
  let S := Max.max B C
  refine Exists.elim (data.2.2 L cal) fun d hd => ?_
  let e := openHomologyMap (2*p) inside d
  refine Exists.elim (compact_match X p hp B C R le e) fun H h =>
    Exists.elim h.2.2 fun i hi => Exists.elim hi fun w hw => ?_
  let u := openHomologyMap (2*p-1) (i.trans (inf_le_inf le_rfl le)) w
  have eq : cutInside X p A S F d = openHomologyMap (2*p) (sup_le_sup le_rfl le) e :=
    DFunLike.congr_fun (openHomologyMap_comp (2*p) inside (sup_le_sup le_rfl le)) d
  have hit : matched p hp C B u (cutInside X p A S F d) := by rw [eq]; exact hw.2
  have lift : linkLift X p hp C B b u := by
    refine Exists.intro _ (And.intro hit ?_)
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p)
      (cutInclusion X A S F) le_top) d).symm.trans hd.1
  have left := readTerm_cut X p hp A B C r g F d u hit
  have right := readTerm_cut X p hp A B C r j F d u hit
  have sum : readTerm X p hp B C r g u + readTerm X p hp B C r j u = 1 := by
    rw [left, right]
    exact hd.2.2.2
  have ne : Not (u = 0) := by
    intro zero
    rw [zero, map_zero, map_zero, add_zero] at sum
    exact zero_ne_one sum
  refine Exists.intro H (And.intro h.1 (And.intro h.2.1
    (Exists.intro i (Exists.intro w (And.intro lift (And.intro ne
      (And.intro (left.trans hd.2.1) (And.intro (right.trans hd.2.2.1)
        (And.intro sum ?_)))))))))
  exact compact_link_cost X p H R (i.trans inf_le_right) w hw.1

abbrev offLevel (Z : Closeds X.left) := Min.min C (outside X Z)

/-- Every tuple receives its own center, with all coordinates chosen
in the supplied infinite sets. Only one algebraic deletion is made. -/
def sharedLevels {I : Type} (a : I -> Fin p -> Set Complex)
    (q : I -> ContinuousMap C (Fin p -> Complex)) (Z : Closeds X.left) : Prop :=
  codimAtLeast X p Z /\
  forall i, Exists fun c : Fin p -> Complex =>
    (forall j, Membership.mem (a i j) (c j)) /\
    (forall y : C, q i y = c ->
      Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val)) /\
    Exists fun f : patchLink X p (offLevel X C Z) =>
      forall y : offLevel X C Z, (f y).val = q i (Subtype.mk y.val y.property.1) - c

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
theorem select_shared_levels {I : Type} [Fintype I] (a : I -> Fin p -> Set Complex)
    (q : I -> ContinuousMap C (Fin p -> Complex))
    (large : forall i j, (a i j).Infinite)
    (levels : forall i j, closedLevels X C (fun y => q i y j)) :
    Exists fun Z => sharedLevels X p C a q Z := by
  classical
  have pick (i : I) := select_levels X C p (q i) (levels i) (a i) (large i)
  let c (i : I) := (pick i).choose
  let P (i : I) := (pick i).choose_spec.2.choose
  have depth (s : Finset I) : codimAtLeast X p (s.sup P) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun _ h => False.elim h
    | @insert i s _ ih =>
      rw [Finset.sup_insert]
      exact depth_union X (pick i).choose_spec.2.choose_spec.1 ih
  let Z := Finset.univ.sup P
  refine Exists.intro Z (And.intro (depth _) ?_)
  intro i
  have cover (y : C) (eq : q i y = c i) :
      Membership.mem (Z : Set X.left) (Point.underlying (X := X) y.val) :=
    (show P i <= Z from Finset.le_sup (Finset.mem_univ i))
      ((pick i).choose_spec.2.choose_spec.2 y eq)
  let W := offLevel X C Z
  let m : W -> C := fun y => Subtype.mk y.val y.property.1
  have cont : Continuous m := continuous_subtype_val.subtype_mk _
  have nz (y : W) : Not (q i (m y) - c i = 0) :=
    fun eq => y.property.2.2 (cover (m y) (sub_eq_zero.mp eq))
  let f : patchLink X p W := TopCat.ofHom (ContinuousMap.mk
    (fun y => Subtype.mk (q i (m y) - c i) (nz y))
    ((((q i).continuous.comp cont).sub continuous_const).subtype_mk nz))
  exact Exists.intro (c i) (And.intro (pick i).choose_spec.1
    (And.intro cover (Exists.intro f (fun _ => rfl))))

end
end LegendreTensor.Hodge
