/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SeparatedBands

/-!
# Every selection of bands on the same relative boundary
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))
    (U : Opens (TopCat.of (ComplexPoint X))) (b : PeriodDomain X p)
    (P : Nat -> Opens (TopCat.of (ComplexPoint X)))

abbrev bandUnion := Max.max (iSup P) U

def bandSide (S : Set Nat) := Max.max (iSup (fun i : S => P i.val)) U

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem bandSide_le (S : Set Nat) : bandSide X U P S <= bandUnion X U P :=
  sup_le_sup (iSup_le fun i => le_iSup P i.val) le_rfl

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem in_bandSide {S : Set Nat} {i : Nat} (hi : Membership.mem S i) :
    Max.max (P i) U <= bandSide X U P S :=
  sup_le_sup (le_iSup (fun j : S => P j.val) (Subtype.mk i hi)) le_rfl

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem band_partition (S : Set Nat) :
    Max.max (bandSide X U P S) (bandSide X U P (Set.compl S)) = bandUnion X U P := by
  refine le_antisymm (sup_le (bandSide_le X U P S) (bandSide_le X U P _))
    (sup_le (iSup_le fun i => ?_) (le_sup_right.trans le_sup_left))
  by_cases h : Membership.mem S i
  next => exact le_sup_left.trans ((in_bandSide X U P h).trans le_sup_left)
  next =>
    have m : Membership.mem (Set.compl S) i := h
    exact le_sup_left.trans ((in_bandSide X U P m).trans le_sup_right)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem band_partition_overlap
    (disj : forall i j : Nat, Not (j = i) -> forall y, Membership.mem (P i) y ->
      Membership.mem (P j) y -> False) (S : Set Nat) :
    Min.min (bandSide X U P S) (bandSide X U P (Set.compl S)) <= U := by
  intro y h
  refine Or.elim h.1 (fun a => ?_) id
  refine Or.elim h.2 (fun b => ?_) id
  refine Exists.elim (Opens.mem_iSup.mp a) fun i hi =>
    Exists.elim (Opens.mem_iSup.mp b) fun j hj => ?_
  exact False.elim (disj i.val j.val (fun e => j.property
    (by rw [e]; exact i.property)) y hi hj)

/-- The reader comes from cohomology relative to the omitted side.
Keep its value on every cycle on the selected side. -/
def readsBands (S : Set Nat) (L : Module.Dual Rat (OpenGroup (2*p) (bandUnion X U P))) :
    Prop :=
  (forall d : OpenGroup (2*p) (bandSide X U P S),
    L (openHomologyMap (2*p) (bandSide_le X U P S) d) =
      rationalPeriod X p v (openHomologyMap (2*p) (show bandSide X U P S <= Top.top
        from le_top) d)) /\
  (forall d : OpenGroup (2*p) (bandSide X U P (Set.compl S)),
    L (openHomologyMap (2*p) (bandSide_le X U P (Set.compl S)) d) = 0)

private theorem read_partition (B C Z : Opens (TopCat.of (ComplexPoint X))) (hb : B <= Z)
    (hc : C <= Z) (cover : Max.max B C = Z) (quiet : quietOn X p v (Min.min B C)) :
    Exists fun L : Module.Dual Rat (OpenGroup (2*p) Z) =>
      (forall d, L (openHomologyMap (2*p) hb d) =
        rationalPeriod X p v (openHomologyMap (2*p) (show B <= Top.top from le_top) d)) /\
      (forall d, L (openHomologyMap (2*p) hc d) = 0) := by
  subst Z
  refine Exists.elim (window_class X p v B C quiet) fun c h =>
    Exists.intro (windowValue X p B C c) (And.intro h (window_right X p B C c))

theorem select_bands (quiet : quietOn X p v U)
    (disj : forall i j : Nat, Not (j = i) -> forall y, Membership.mem (P i) y ->
      Membership.mem (P j) y -> False) (S : Set Nat) :
    Exists fun L => readsBands X p v U P S L :=
  read_partition X p v _ _ _ (bandSide_le X U P S) (bandSide_le X U P (Set.compl S))
    (band_partition X U P S)
    (quietOn.shrink X p v quiet (band_partition_overlap X U P disj S))

def bandMap (i : Nat) :=
  openHomologyMap (2*p) (show Max.max (P i) U <= bandUnion X U P from
    sup_le_sup (le_iSup P i) le_rfl)

theorem readsBands.selected {S : Set Nat}
    {L : Module.Dual Rat (OpenGroup (2*p) (bandUnion X U P))} (read : readsBands X p v U P S L)
    {i : Nat} (mem : Membership.mem S i) (c : OpenGroup (2*p) (Max.max (P i) U))
    (lift : openHomologyMap (2*p) (show Max.max (P i) U <= Top.top from le_top) c = b)
    (one : rationalPeriod X p v b = 1) :
    L (bandMap X p U P i c) = 1 := by
  let h := in_bandSide X U P mem
  have e := DFunLike.congr_fun (openHomologyMap_comp (2*p) h (bandSide_le X U P S)) c
  have r := DFunLike.congr_fun (openHomologyMap_comp (2*p) h le_top) c
  exact (congrArg L e).trans ((read.1 _).trans
    ((congrArg (rationalPeriod X p v) (r.symm.trans lift)).trans one))

theorem readsBands.omitted {S : Set Nat}
    {L : Module.Dual Rat (OpenGroup (2*p) (bandUnion X U P))} (read : readsBands X p v U P S L)
    {i : Nat} (mem : Not (Membership.mem S i)) (c : OpenGroup (2*p) (Max.max (P i) U)) :
    L (bandMap X p U P i c) = 0 := by
  have off : Membership.mem (Set.compl S) i := mem
  let h := in_bandSide X U P off
  have e := DFunLike.congr_fun (openHomologyMap_comp (2*p) h (bandSide_le X U P _)) c
  exact (congrArg L e).trans (read.2 _)

theorem readsBands.base {S : Set Nat}
    {L : Module.Dual Rat (OpenGroup (2*p) (bandUnion X U P))} (read : readsBands X p v U P S L)
    (c : OpenGroup (2*p) U) :
    L (openHomologyMap (2*p) (show U <= bandUnion X U P from le_sup_right) c) = 0 := by
  let h : U <= bandSide X U P (Set.compl S) := le_sup_right
  have e := DFunLike.congr_fun (openHomologyMap_comp (2*p) h (bandSide_le X U P _)) c
  exact (congrArg L e).trans (read.2 _)

end
end LegendreTensor.Hodge
