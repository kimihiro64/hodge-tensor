/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocalDifference

/-!
# Disjoint additions to the same quiet open
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))

variable {n : Nat} (t : Fin n -> V)

/-- Choose pairwise disjoint additions, leaving the common quiet
part untouched. No point of the old omission is added. -/
theorem disjoint_windows (inj : Function.Injective t)
    (safe : forall i, Membership.mem (outside X A) (t i).val) :
    Exists fun P : Fin n -> Opens (TopCat.of (ComplexPoint X)) =>
      (forall i, Membership.mem (P i) (t i).val) /\
      (forall i, P i <= Min.min V (outside X A)) /\
      forall i j, Not (j = i) -> forall x, Membership.mem (P i) x ->
        Not (Membership.mem (P j) x) := by
  let q (i : Fin n) := (t i).val
  refine Exists.elim (Set.finite_range q).t2_separation fun D hd => ?_
  let P (i : Fin n) : Opens (TopCat.of (ComplexPoint X)) :=
    Min.min (Min.min V (outside X A)) (Opens.mk (D (q i)) (hd.1 _).2)
  refine Exists.intro P (And.intro ?_ (And.intro (fun _ => inf_le_left) ?_))
  next => exact fun i => And.intro (And.intro (t i).property (safe i)) (hd.1 _).1
  next =>
    intro i j ne x hi hj
    apply ne
    apply inj
    apply Subtype.ext
    exact Set.pairwiseDisjoint_iff.mp hd.2 (Set.mem_range_self j)
      (Set.mem_range_self i) (Exists.intro x (And.intro hj.2 hi.2))

variable (P : Fin n -> Opens (TopCat.of (ComplexPoint X)))

abbrev allWindows := Max.max (iSup P) U

abbrev otherWindows (i : Fin n) :=
  Max.max (iSup fun k : Subtype (fun j => Not (j = i)) => P k.val) U

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem window_cover (i : Fin n) :
    Max.max (Max.max (P i) U) (otherWindows X U P i) = allWindows X U P := by
  apply le_antisymm
  next =>
    exact sup_le (sup_le_sup (le_iSup P i) le_rfl)
      (sup_le_sup (iSup_le (fun k => le_iSup P k.val)) le_rfl)
  next =>
    refine sup_le (iSup_le ?_) (le_sup_right.trans le_sup_left)
    intro j
    by_cases e : j = i
    next =>
      subst j
      exact le_sup_left.trans le_sup_left
    next =>
      have h : P j <= iSup (fun k : Subtype (fun a => Not (a = i)) => P k.val) :=
        le_iSup (fun k : Subtype (fun a => Not (a = i)) => P k.val) (Subtype.mk j e)
      exact h.trans (le_sup_left.trans le_sup_right)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem window_overlap (disj : forall i j, Not (j = i) -> forall x, Membership.mem (P i) x ->
    Not (Membership.mem (P j) x)) (i : Fin n) :
    Min.min (Max.max (P i) U) (otherWindows X U P i) <= U := by
  intro x h
  refine Or.elim h.1 (fun h1 => ?_) id
  refine Or.elim h.2 (fun h2 => ?_) id
  refine Exists.elim (Opens.mem_iSup.mp h2) fun k hk => ?_
  exact False.elim (disj i k.val k.property x h1 hk)

private theorem separate_two (B C Z : Opens (TopCat.of (ComplexPoint X)))
    (eq : Max.max B C = Z) (quiet : quietOn X p v (Min.min B C)) :
    Exists fun L : Module.Dual Rat (OpenGroup (2*p) Z) =>
      (forall h : B <= Z, forall d : OpenGroup (2*p) B,
        L (openHomologyMap (2*p) h d) =
          rationalPeriod X p v (openHomologyMap (2*p) (show B <= Top.top from le_top) d)) /\
      forall h : C <= Z, forall d : OpenGroup (2*p) C, L (openHomologyMap (2*p) h d) = 0 := by
  subst Z
  refine Exists.elim (window_class X p v B C quiet) fun c hc =>
    Exists.intro (windowValue X p B C c) (And.intro (fun _ => hc) (fun _ => ?_))
  exact window_right X p B C c

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ith period can be read while killing contributions from all
other pieces. Its restriction to the quiet open is zero. -/
theorem window_selector (quiet : quietOn X p v U)
    (disj : forall i j, Not (j = i) -> forall x, Membership.mem (P i) x ->
      Not (Membership.mem (P j) x)) (i : Fin n) :
    Exists fun L : Module.Dual Rat (OpenGroup (2*p) (allWindows X U P)) =>
      (forall d : OpenGroup (2*p) U, L (openHomologyMap (2*p) le_sup_right d) = 0) /\
      forall j : Fin n, forall d : OpenGroup (2*p) (Max.max (P j) U),
        L (openHomologyMap (2*p) (sup_le_sup (le_iSup P j) le_rfl) d) =
          if i = j then rationalPeriod X p v
            (openHomologyMap (2*p) (show Max.max (P j) U <= Top.top from le_top) d) else 0 := by
  let C := otherWindows X U P i
  have sub : C <= allWindows X U P :=
    sup_le_sup (iSup_le (fun k => le_iSup P k.val)) le_rfl
  have small := quietOn.shrink X p v quiet (window_overlap X U P disj i)
  refine Exists.elim (separate_two X p v _ _ _ (window_cover X U P i) small) fun L hl =>
    Exists.intro L (And.intro ?_ ?_)
  next =>
    intro d
    have e := DFunLike.congr_fun (openHomologyMap_comp (2*p)
      (show U <= C from le_sup_right) sub) d
    exact (congrArg L e).trans (hl.2 sub _)
  next =>
    intro j d
    by_cases same : i = j
    next =>
      subst j
      rw [ite_eq_left rfl]
      exact hl.1 _ d
    next =>
      rw [ite_eq_right same]
      have part : Max.max (P j) U <= C := sup_le_sup
        (le_iSup (fun k : Subtype (fun a => Not (a = i)) => P k.val)
          (Subtype.mk j (Ne.symm same))) le_rfl
      have e := DFunLike.congr_fun (openHomologyMap_comp (2*p) part sub) d
      exact (congrArg L e).trans (hl.2 sub _)

end
end LegendreTensor.Hodge
